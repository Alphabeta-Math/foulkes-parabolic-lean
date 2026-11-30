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

private theorem initialHighestLineInIrred {r : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    {σ : Representation ℂ (GL (Fin r) ℂ) M} [σ.IsIrreducible]
    (hσ : IsRationalRep σ) {l : Fin r → ℤ} {w : M} (hw0 : w ≠ 0)
    (hw : w ∈ weightSpace σ l)
    (hrw : ∀ (i j : Fin r) (hij : i < j) (t : ℂ), σ (transvectionUnit hij.ne t) w = w)
    (μ : Fin r → ℤ) (x : M) (hx : x ∈ weightSpace σ μ)
    (hrx : ∀ (i j : Fin r) (hij : i < j) (t : ℂ), σ (transvectionUnit hij.ne t) x = x) :
    x = 0 ∨ μ = l ∧ ∃ a : ℂ, a • w = x := by
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  letI := LieRingModule.compLieHom M hσ.differential
  letI := LieModule.compLieHom M hσ.differential
  letI : LieModule.IsIrreducible ℂ (Matrix (Fin r) (Fin r) ℂ) M :=
    hσ.isIrreducible_differential
  have hwt := hσ.isGlHighestWeightVector_differential hw0 hw hrw
  have hxt := hσ.isGlHighestWeightVector_differential hx0 hx hrx
  have heq := hwt.weight_eq_of_isIrreducible hxt
  have hμ : μ = l := funext fun i => Int.cast_injective (congrFun heq i)
  subst μ
  refine Or.inr ⟨rfl, ?_⟩
  apply Submodule.mem_span_singleton.mp
  rw [← weightSpace_eq_span_singleton_of_isGlHighestWeightVector_of_lieSpan_eq_top
    hwt (lieSpan_singleton_eq_top_of_ne_zero hw0)]
  exact (mem_weightSpace_glWeightEquiv_iff _ _).mpr hxt.lie_single_self_eq_smul

private theorem initialDirectSumHighestLine {r : ℕ} {V I : Type*}
    [AddCommGroup V] [Module ℂ V]
    (M : I → Type*) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    {τ : Representation ℂ (GL (Fin r) ℂ) V}
    {σ : ∀ a, Representation ℂ (GL (Fin r) ℂ) (M a)}
    (f : τ.Equiv (Representation.directSum σ))
    (l : I → Fin r → ℤ) (hl : Function.Injective l)
    (u : ∀ a, M a) (hu0 : ∀ a, u a ≠ 0)
    (hu : ∀ a, u a ∈ weightSpace (σ a) (l a))
    (hur : ∀ a (i j : Fin r) (hij : i < j) (t : ℂ), σ a (transvectionUnit hij.ne t) (u a) = u a)
    (hline : ∀ a (μ : Fin r → ℤ) (x : M a), x ∈ weightSpace (σ a) μ →
      (∀ (i j : Fin r) (hij : i < j) (t : ℂ), σ a (transvectionUnit hij.ne t) x = x) →
      x = 0 ∨ μ = l a ∧ ∃ b : ℂ, b • u a = x)
    (a₀ : I) :
    ∃ w : V, w ≠ 0 ∧ ∀ x : V, x ∈ (ℂ ∙ w : Submodule ℂ V) ↔
      x ∈ weightSpace τ (l a₀) ∧
      ∀ (i j : Fin r) (hij : i < j) (t : ℂ), τ (transvectionUnit hij.ne t) x = x := by
  classical
  let w := f.symm (DFinsupp.single a₀ (u a₀))
  have hw0 : w ≠ 0 := by
    intro h
    have hz : (DFinsupp.single a₀ (u a₀) : Π₀ a : I, M a) = 0 := by
      simpa only [w, Representation.Equiv.apply_symm_apply, map_zero] using congrArg f h
    exact hu0 a₀ (by simpa using congrArg (fun b : Π₀ a : I, M a => b a₀) hz)
  have intertwine (g : GL (Fin r) ℂ) (x : V) (a : I) :
      f (τ g x) a = σ a g (f x a) := by
    have hh := LinearMap.congr_fun (f.toIntertwiningMap.isIntertwining' g) x
    change f (τ g x) = (Representation.directSum σ g) (f x) at hh
    rw [hh]
    simp [Representation.directSum]
  have hfw : f w = DFinsupp.single a₀ (u a₀) := f.apply_symm_apply _
  have hdiag (t : Fin r → ℂˣ) :
      τ (diagGL t) w = (weightChar ℂ (l a₀) t : ℂ) • w := by
    apply f.injective
    change f (τ (diagGL t) w) = f ((weightChar ℂ (l a₀) t : ℂ) • w)
    rw [map_smul]
    apply DFinsupp.ext
    intro a
    rw [intertwine, DFinsupp.smul_apply, hfw]
    by_cases ha : a = a₀
    · subst a
      simpa only [DFinsupp.single_eq_same] using apply_of_mem_weightSpace (hu a₀) t
    · rw [DFinsupp.single_eq_of_ne ha, map_zero, smul_zero]
  have hroot (i j : Fin r) (hij : i < j) (t : ℂ) :
      τ (transvectionUnit hij.ne t) w = w := by
    apply f.injective
    change f (τ (transvectionUnit hij.ne t) w) = f w
    apply DFinsupp.ext
    intro a
    rw [intertwine, hfw]
    by_cases ha : a = a₀
    · subst a
      simpa only [DFinsupp.single_eq_same] using
        hur a₀ i j hij t
    · rw [DFinsupp.single_eq_of_ne ha, map_zero]
  refine ⟨w, hw0, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨Submodule.smul_mem _ _ ((mem_weightSpace_iff _ _ _).mpr hdiag),
      fun i j hij t => (map_smul _ _ _).trans (congrArg (b • ·) (hroot i j hij t))⟩
  · rintro ⟨hx, hxroot⟩
    have hc (a : I) :
        f x a = 0 ∨ l a₀ = l a ∧
          ∃ b : ℂ, b • u a = f x a := by
      apply hline a
      · apply (mem_weightSpace_iff _ _ _).mpr
        intro t
        have e₁ := apply_of_mem_weightSpace hx t
        change τ (diagGL t) x = _ at e₁
        rw [← intertwine, e₁, map_smul, DFinsupp.smul_apply]
      · intro i j hij t
        rw [← intertwine, hxroot i j hij t]
    have hxa (a : I) (ha : a ≠ a₀) : f x a = 0 := by
      obtain hz | ⟨heq, _⟩ := hc a
      · exact hz
      · exact (ha (hl heq.symm)).elim
    have hxμ : f x a₀ ∈ weightSpace (σ a₀) (l a₀) := by
      apply (mem_weightSpace_iff _ _ _).mpr
      intro t
      change σ a₀ (diagGL t) (f x a₀) = _
      have e₁ := apply_of_mem_weightSpace hx t
      change τ (diagGL t) x = _ at e₁
      rw [← intertwine, e₁, map_smul, DFinsupp.smul_apply]
    have hxroot' (i j : Fin r) (hij : i < j) (t : ℂ) :
        σ a₀ (transvectionUnit hij.ne t) (f x a₀) = f x a₀ := by
      change σ a₀ (transvectionUnit hij.ne t) (f x a₀) = _
      rw [← intertwine, hxroot i j hij t]
    have hex : ∃ b : ℂ, b • u a₀ = f x a₀ := by
      obtain hz | ⟨_, he⟩ := hline a₀ (l a₀) (f x a₀) hxμ hxroot'
      · exact ⟨0, (zero_smul _ _).trans hz.symm⟩
      · exact he
    obtain ⟨b, hb⟩ := hex
    refine Submodule.mem_span_singleton.mpr ⟨b, f.injective ?_⟩
    change f (b • w) = f x
    rw [map_smul, hfw]
    apply DFinsupp.ext
    intro a
    rw [DFinsupp.smul_apply]
    by_cases ha : a = a₀
    · subst a
      rw [DFinsupp.single_eq_same, hb]
    · rw [DFinsupp.single_eq_of_ne ha, hxa a ha, smul_zero]


private abbrev InitialWeylCarrier (n : ℕ) (m : YoungDiagram) : Type :=
  ↥(weylModuleOfShape ℂ n m).toSubmodule

attribute [local irreducible] TauCeti.DominantWeight.detShiftShape

-- Name the carrier instances so elaboration can use them without reducing the
-- ambient tensor power. Both are the instances of the defining submodule.
noncomputable local instance (priority := 2000) initialWeylCarrierGroup (n : ℕ) (m : YoungDiagram) :
    AddCommGroup (InitialWeylCarrier n m) :=
  Submodule.addCommGroup (weylModuleOfShape ℂ n m).toSubmodule

noncomputable local instance (priority := 2000) initialWeylCarrierMonoid (n : ℕ) (m : YoungDiagram) :
    AddCommMonoid (InitialWeylCarrier n m) :=
  Submodule.addCommMonoid (weylModuleOfShape ℂ n m).toSubmodule

noncomputable local instance (priority := 2000) initialWeylCarrierModule (n : ℕ) (m : YoungDiagram) :
    Module ℂ (InitialWeylCarrier n m) :=
  Submodule.module (weylModuleOfShape ℂ n m).toSubmodule

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 3500000 in
private theorem initialWeylModelEquiv {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} [ρ.IsIrreducible]
    (hρ : IsRationalRep ρ) (l : DominantWeight r)
    {v : V} (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ l.1)
    (hr : ∀ (i j : Fin r) (hij : i < j) (t : ℂ), ρ (transvectionUnit hij.ne t) v = v) :
    Nonempty (Representation.Equiv ρ (rationalWeylRep ℂ r l)) := by
  let M := ↥(weylModuleOfShape ℂ r l.detShiftShape).toSubmodule
  let _ : AddCommGroup M := inferInstanceAs
    (AddCommGroup ↥(weylModuleOfShape ℂ r l.detShiftShape).toSubmodule)
  let σ : Representation ℂ (GL (Fin r) ℂ) M := rationalWeylRep ℂ r l
  change Nonempty (Representation.Equiv ρ σ)
  have hσ : IsRationalRep σ := isRationalRep_rationalWeylRep r l
  let _ : Representation.IsIrreducible (V := M) σ :=
    isIrreducible_rationalWeylRep ℂ r l
  have htop : weightSpace σ l.1 ≠ ⊥ := weightSpace_rationalWeylRep_self_ne_bot ℂ l
  obtain ⟨top, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (R := ℂ) (M := M) htop
  have hfix (i j : Fin r) (hij : i < j) (t : ℂ) : σ (transvectionUnit hij.ne t) top = top :=
    rationalWeylRep_apply_transvectionUnit_eq_self l hij ht t
  exact hρ.nonempty_equiv_of_highestWeightVector (V := M) (σ := σ) hσ hv0 hv hr ht0 ht hfix

private theorem initialWeylTopCertificate {r : ℕ} (l : DominantWeight r) :
    ∃ u : InitialWeylCarrier r l.detShiftShape, u ≠ 0 ∧
      u ∈ weightSpace (rationalWeylRep ℂ r l) l.1 ∧
      (∀ (i j : Fin r) (hij : i < j) (t : ℂ),
        rationalWeylRep ℂ r l (transvectionUnit hij.ne t) u = u) ∧
      ∀ (ν : Fin r → ℤ) (x : InitialWeylCarrier r l.detShiftShape),
        x ∈ weightSpace (rationalWeylRep ℂ r l) ν →
        (∀ (i j : Fin r) (hij : i < j) (t : ℂ),
          rationalWeylRep ℂ r l (transvectionUnit hij.ne t) x = x) →
        x = 0 ∨ ν = l.1 ∧ ∃ b : ℂ, b • u = x := by
  let M := InitialWeylCarrier r l.detShiftShape
  let σ : Representation ℂ (GL (Fin r) ℂ) M := rationalWeylRep ℂ r l
  let _ : Representation.IsIrreducible (V := M) σ := isIrreducible_rationalWeylRep ℂ r l
  have ht : weightSpace σ l.1 ≠ ⊥ := weightSpace_rationalWeylRep_self_ne_bot ℂ l
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (R := ℂ) (M := M) ht
  have hur (i j : Fin r) (hij : i < j) (t : ℂ) : σ (transvectionUnit hij.ne t) u = u :=
    rationalWeylRep_apply_transvectionUnit_eq_self l hij hu t
  exact ⟨u, hu0, hu, hur, initialHighestLineInIrred
    (M := M) (σ := σ) (isRationalRep_rationalWeylRep r l) hu0 hu hur⟩

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 3500000 in
private theorem initialCanonicalBlockLine {r : ℕ} (l : DominantWeight (r+1))
    (μ : DominantWeight r) (hμ : Interlaces l.1 μ.1) :
    ∃ w : InitialWeylCarrier (r+1) l.detShiftShape,
      w ≠ 0 ∧ ∀ x : InitialWeylCarrier (r+1) l.detShiftShape,
        x ∈ (ℂ ∙ w : Submodule ℂ (InitialWeylCarrier (r+1) l.detShiftShape)) ↔
        x ∈ weightSpace ((rationalWeylRep ℂ (r+1) l).comp (glBlockSucc ℂ r)) μ.1 ∧
        ∀ (i j : Fin r) (hij : i < j) (t : ℂ),
          rationalWeylRep ℂ (r+1) l (glBlockSucc ℂ r (transvectionUnit hij.ne t)) x = x := by
  classical
  let I := ↥(interlacingWeights l)
  let M (a : I) := ↥(weylModuleOfShape ℂ r (a : DominantWeight r).detShiftShape).toSubmodule
  let _ (a : I) : AddCommGroup (M a) := inferInstanceAs (AddCommGroup
    ↥(weylModuleOfShape ℂ r (a : DominantWeight r).detShiftShape).toSubmodule)
  let _ (a : I) : Module ℂ (M a) := inferInstanceAs (Module ℂ
    ↥(weylModuleOfShape ℂ r (a : DominantWeight r).detShiftShape).toSubmodule)
  let σa (a : I) : Representation ℂ (GL (Fin r) ℂ) (M a) := rationalWeylRep ℂ r a
  obtain ⟨f⟩ := nonempty_equiv_rationalWeylRep_comp_glBlockSucc r l
  let a₀ : I := ⟨μ, mem_interlacingWeights.mpr hμ⟩
  let row (a : I) : Fin r → ℤ := (a : DominantWeight r).1
  have htop (a : I) := initialWeylTopCertificate (a : DominantWeight r)
  let u (a : I) : M a := (htop a).choose
  have hu0 (a : I) : u a ≠ 0 := (htop a).choose_spec.1
  have hu (a : I) : u a ∈ weightSpace (σa a) (row a) := (htop a).choose_spec.2.1
  have hur (a : I) (i j : Fin r) (hij : i < j) (t : ℂ) :
      σa a (transvectionUnit hij.ne t) (u a) = u a := (htop a).choose_spec.2.2.1 i j hij t
  have hline (a : I) (ν : Fin r → ℤ) (x : M a) (hx : x ∈ weightSpace (σa a) ν)
      (hrx : ∀ (i j : Fin r) (hij : i < j) (t : ℂ), σa a (transvectionUnit hij.ne t) x = x) :
      x = 0 ∨ ν = row a ∧ ∃ b : ℂ, b • u a = x :=
    (htop a).choose_spec.2.2.2 ν x hx hrx
  let τ : Representation ℂ (GL (Fin r) ℂ)
      ↥(weylModuleOfShape ℂ (r+1) l.detShiftShape).toSubmodule :=
      (rationalWeylRep ℂ (r+1) l).comp (glBlockSucc ℂ r)
  have ff : Representation.Equiv τ (Representation.directSum σa) := f
  exact initialDirectSumHighestLine M (τ := τ) (σ := σa) ff row
    (fun _ _ h => Subtype.ext (Subtype.ext h)) u hu0 hu hur hline a₀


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
  obtain ⟨e⟩ := initialWeylModelEquiv hρ l hv0 hv hr
  obtain ⟨w, hw0, hw⟩ := initialCanonicalBlockLine l μ hμ
  let σ := rationalWeylRep ℂ (r+1) l
  let eblock : Representation.Equiv (ρ.comp (glBlockSucc ℂ r)) (σ.comp (glBlockSucc ℂ r)) :=
    Representation.Equiv.mk e.toLinearEquiv fun g =>
      e.toIntertwiningMap.isIntertwining' (glBlockSucc ℂ r g)
  have hmem (x : V) : x ∈ (ℂ ∙ eblock.symm w : Submodule ℂ V) ↔
      eblock x ∈ (ℂ ∙ w : Submodule ℂ _) := by
    simp only [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, by rw [map_smul, Representation.Equiv.apply_symm_apply]⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, eblock.injective ?_⟩
      change eblock (a • eblock.symm w) = eblock x
      rw [map_smul, Representation.Equiv.apply_symm_apply]
      exact ha
  have hzero : eblock.symm w ≠ 0 := fun h =>
    hw0 (by simpa only [Representation.Equiv.apply_symm_apply, map_zero] using congrArg eblock h)
  refine ⟨eblock.symm w, hzero, fun x => ?_⟩
  rw [hmem, hw]
  have hmap (g : GL (Fin r) ℂ) :
      eblock (ρ (glBlockSucc ℂ r g) x) = σ (glBlockSucc ℂ r g) (eblock x) :=
    LinearMap.congr_fun (eblock.toIntertwiningMap.isIntertwining' g) x
  have hwgt : eblock x ∈ weightSpace (σ.comp (glBlockSucc ℂ r)) μ.1 ↔
      x ∈ weightSpace (ρ.comp (glBlockSucc ℂ r)) μ.1 := by
    rw [mem_weightSpace_iff, mem_weightSpace_iff]
    simp only [MonoidHom.comp_apply, ← hmap, ← map_smul, EmbeddingLike.apply_eq_iff_eq]
  rw [hwgt]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hh i j hij t
    apply eblock.injective
    exact (hmap (transvectionUnit hij.ne t)).trans (hh i j hij t)
  · intro hh i j hij t
    exact (hmap (transvectionUnit hij.ne t)).symm.trans
      (congrArg eblock (hh i j hij t))

end
