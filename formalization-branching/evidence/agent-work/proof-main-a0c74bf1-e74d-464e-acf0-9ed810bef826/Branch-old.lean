import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility

import FoulkesBranching.WeylRootPowerOverlapTransfer
import Mathlib.RingTheory.Nilpotent.Exp

set_option maxHeartbeats 2000000

section
open TauCeti Finset Representation
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem initialWeylTopLine {r : ℕ} (l : DominantWeight r) :
    ∃ w : (weylModuleOfShape ℂ r l.detShiftShape).toSubmodule, w ≠ 0 ∧
      ∀ (μ : Fin r → ℤ) (x : (weylModuleOfShape ℂ r l.detShiftShape).toSubmodule),
        x ∈ weightSpace (rationalWeylRep ℂ r l) μ →
        (∀ (i j : Fin r) (hij : i < j) (t : ℂ),
          rationalWeylRep ℂ r l (transvectionUnit hij.ne t) x = x) →
        x = 0 ∨ μ = l.1 ∧ ∃ a : ℂ, a • w = x := by
  let M := (weylModuleOfShape ℂ r l.detShiftShape).toSubmodule
  let σ := rationalWeylRep ℂ r l
  have hσ : IsRationalRep σ := isRationalRep_rationalWeylRep r l
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp (weightSpace_rationalWeylRep_self_ne_bot ℂ l)
  refine ⟨w, hw0, fun μ x hx hr => ?_⟩
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  letI := LieRingModule.compLieHom M hσ.differential
  letI := LieModule.compLieHom M hσ.differential
  letI : LieModule.IsIrreducible ℂ (Matrix (Fin r) (Fin r) ℂ) M :=
    hσ.isIrreducible_differential
  have hwt := hσ.isGlHighestWeightVector_differential hw0 hw
    (fun _ _ hij t => rationalWeylRep_apply_transvectionUnit_eq_self l hij hw t)
  have hxt := hσ.isGlHighestWeightVector_differential hx0 hx hr
  have heq := hwt.weight_eq_of_isIrreducible hxt
  have hμ : μ = l.1 := funext fun i => Int.cast_injective (congrFun heq i)
  subst μ
  refine Or.inr ⟨rfl, ?_⟩
  apply Submodule.mem_span_singleton.mp
  rw [← weightSpace_eq_span_singleton_of_isGlHighestWeightVector_of_lieSpan_eq_top
    hwt (lieSpan_singleton_eq_top_of_ne_zero hw0)]
  exact (mem_weightSpace_glWeightEquiv_iff _ _).mpr hxt.lie_single_self_eq_smul

private theorem initialWeylTopGenerator {r : ℕ} (l : DominantWeight r) :
    ∃ w : (weylModuleOfShape ℂ r l.detShiftShape).toSubmodule, w ≠ 0 ∧
      w ∈ weightSpace (rationalWeylRep ℂ r l) l.1 ∧
      ∀ (μ : Fin r → ℤ) (x : (weylModuleOfShape ℂ r l.detShiftShape).toSubmodule),
        x ∈ weightSpace (rationalWeylRep ℂ r l) μ →
        (∀ (i j : Fin r) (hij : i < j) (t : ℂ),
          rationalWeylRep ℂ r l (transvectionUnit hij.ne t) x = x) →
        x = 0 ∨ μ = l.1 ∧ ∃ a : ℂ, a • w = x := by
  obtain ⟨w, hw, h⟩ := initialWeylTopLine l
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp (weightSpace_rationalWeylRep_self_ne_bot ℂ l)
  obtain hzero | ⟨_, a, ha⟩ := h _ u hu
    (fun _ _ hij t => rationalWeylRep_apply_transvectionUnit_eq_self l hij hu t)
  · exact (hu0 hzero).elim
  have ha0 : a ≠ 0 := by rintro rfl; exact hu0 (by simpa using ha.symm)
  refine ⟨w, hw, ?_, h⟩
  rw [← inv_smul_smul₀ ha0 w, ha]
  exact Submodule.smul_mem _ _ hu

private theorem initialBlockHighestLine {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (r + 1)) ℂ) V} [ρ.IsIrreducible]
    (hρ : IsRationalRep ρ) (l : DominantWeight (r + 1))
    {v : V} (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ l.1)
    (hr : ∀ (i j : Fin (r+1)) (hij : i < j) (t : ℂ), ρ (transvectionUnit hij.ne t) v = v)
    (μ : DominantWeight r) (hμ : Interlaces l.1 μ.1) :
    ∃ w : V, w ≠ 0 ∧ ∀ x : V,
      x ∈ (ℂ ∙ w : Submodule ℂ V) ↔
        x ∈ weightSpace (ρ.comp (glBlockSucc ℂ r)) μ.1 ∧
        ∀ (i j : Fin r) (hij : i < j) (t : ℂ),
          ρ (glBlockSucc ℂ r (transvectionUnit hij.ne t)) x = x := by
  classical
  let σ := rationalWeylRep ℂ (r+1) l
  obtain ⟨top, htop0, htop, _⟩ := initialWeylTopGenerator l
  obtain ⟨e⟩ := hρ.nonempty_equiv_of_highestWeightVector
    (isRationalRep_rationalWeylRep (r+1) l) hv0 hv hr htop0 htop
    (fun _ _ hij t => rationalWeylRep_apply_transvectionUnit_eq_self l hij htop t)
  let eblock : (ρ.comp (glBlockSucc ℂ r)).Equiv (σ.comp (glBlockSucc ℂ r)) :=
    Representation.Equiv.mk e.toLinearEquiv fun g =>
      e.toIntertwiningMap.isIntertwining' (glBlockSucc ℂ r g)
  let I := ↥(interlacingWeights l)
  let M (a : I) := ↥(weylModuleOfShape ℂ r (a : DominantWeight r).detShiftShape).toSubmodule
  let _ (a : I) : AddCommGroup (M a) := inferInstanceAs (AddCommGroup
    ↥(weylModuleOfShape ℂ r (a : DominantWeight r).detShiftShape).toSubmodule)
  let _ (a : I) : Module ℂ (M a) := inferInstanceAs (Module ℂ
    ↥(weylModuleOfShape ℂ r (a : DominantWeight r).detShiftShape).toSubmodule)
  let σa (a : I) : Representation ℂ (GL (Fin r) ℂ) (M a) := rationalWeylRep ℂ r a
  obtain ⟨f⟩ := nonempty_equiv_rationalWeylRep_comp_glBlockSucc r l
  let f' : (ρ.comp (glBlockSucc ℂ r)).Equiv (Representation.directSum σa) := eblock.trans f
  let a₀ : I := ⟨μ, mem_interlacingWeights.mpr hμ⟩
  obtain ⟨u, hu0, hu, huLine⟩ := initialWeylTopGenerator μ
  let w := f'.symm (DFinsupp.single a₀ u)
  have hw0 : w ≠ 0 := by
    intro h
    have hz : (DFinsupp.single a₀ u : Π₀ a : I, M a) = 0 := by
      simpa [w] using congrArg f' h
    exact hu0 (by simpa using congrArg (fun b : Π₀ a : I, M a => b a₀) hz)
  have intertwine (g : GL (Fin r) ℂ) (x : V) (a : I) :
      f' (ρ (glBlockSucc ℂ r g) x) a = σa a g (f' x a) := by
    have hh := LinearMap.congr_fun (f'.toIntertwiningMap.isIntertwining' g) x
    change f' (ρ (glBlockSucc ℂ r g) x) = (Representation.directSum σa g) (f' x) at hh
    rw [hh]
    simp [Representation.directSum]
  have hfw : f' w = DFinsupp.single a₀ u := f'.apply_symm_apply _
  have hdiag (t : Fin r → ℂˣ) :
      ρ (glBlockSucc ℂ r (diagGL t)) w = (weightChar μ.1 t : ℂ) • w := by
    apply f'.injective
    rw [map_smul]
    ext a
    rw [intertwine, hfw, DFinsupp.smul_apply]
    by_cases ha : a = a₀
    · subst a
      simpa only [DFinsupp.single_eq_same] using apply_of_mem_weightSpace hu t
    · rw [DFinsupp.single_eq_of_ne ha, map_zero, smul_zero]
  have hroot (i j : Fin r) (hij : i < j) (t : ℂ) :
      ρ (glBlockSucc ℂ r (transvectionUnit hij.ne t)) w = w := by
    apply f'.injective
    ext a
    rw [intertwine, hfw]
    by_cases ha : a = a₀
    · subst a
      simpa only [DFinsupp.single_eq_same] using
        rationalWeylRep_apply_transvectionUnit_eq_self μ hij hu t
    · rw [DFinsupp.single_eq_of_ne ha, map_zero]
  refine ⟨w, hw0, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨Submodule.smul_mem _ _ (mem_weightSpace_iff.mpr hdiag),
      fun i j hij t => (map_smul _ _ _).trans (congrArg (b • ·) (hroot i j hij t))⟩
  · rintro ⟨hx, hxroot⟩
    have hc (a : I) :
        f' x a = 0 ∨ μ.1 = (a : DominantWeight r).1 ∧
          ∃ b : ℂ, b • (Classical.choose (initialWeylTopGenerator (a : DominantWeight r))) = f' x a := by
      apply (Classical.choose_spec (initialWeylTopGenerator (a : DominantWeight r))).2.2
      · apply mem_weightSpace_iff.mpr
        intro t
        have e₁ := apply_of_mem_weightSpace hx t
        change ρ (glBlockSucc ℂ r (diagGL t)) x = _ at e₁
        rw [← intertwine, e₁, map_smul, DFinsupp.smul_apply]
      · intro i j hij t
        rw [← intertwine, hxroot i j hij t]
    have hxa (a : I) (ha : a ≠ a₀) : f' x a = 0 := by
      obtain hz | ⟨heq, _⟩ := hc a
      · exact hz
      · exact (ha (Subtype.ext (Subtype.ext heq.symm))).elim
    have hxμ : f' x a₀ ∈ weightSpace (rationalWeylRep ℂ r μ) μ.1 := by
      apply mem_weightSpace_iff.mpr
      intro t
      change σa a₀ (diagGL t) (f' x a₀) = _
      have e₁ := apply_of_mem_weightSpace hx t
      change ρ (glBlockSucc ℂ r (diagGL t)) x = _ at e₁
      rw [← intertwine, e₁, map_smul, DFinsupp.smul_apply]
    have hxroot' (i j : Fin r) (hij : i < j) (t : ℂ) :
        rationalWeylRep ℂ r μ (transvectionUnit hij.ne t) (f' x a₀) = f' x a₀ := by
      change σa a₀ (transvectionUnit hij.ne t) (f' x a₀) = _
      rw [← intertwine, hxroot i j hij t]
    have hex : ∃ b : ℂ, b • u = f' x a₀ := by
      obtain hz | ⟨_, he⟩ := huLine μ.1 (f' x a₀) hxμ hxroot'
      · exact ⟨0, (zero_smul _ _).trans hz.symm⟩
      · exact he
    obtain ⟨b, hb⟩ := hex
    refine Submodule.mem_span_singleton.mpr ⟨b, f'.injective ?_⟩
    rw [map_smul, hfw]
    ext a
    rw [DFinsupp.smul_apply]
    by_cases ha : a = a₀
    · subst a
      rw [DFinsupp.single_eq_same, hb]
    · rw [DFinsupp.single_eq_of_ne ha, hxa a ha, smul_zero]

end
