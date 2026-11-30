import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import FoulkesBranching.InitialLeviHighestLine

set_option maxHeartbeats 2000000

section
open TauCeti Representation Finset
attribute [local instance 100] LieRing.ofAssociativeRing

-- The root coefficient calculation is already checked in branchingTransvectionExp.
-- Its finite action fixes a vector killed by the differential, which lets us
-- implement the Weyl transport on transvections before returning to matrix units.
private theorem admissibleRootFixed {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} (hρ : IsRationalRep ρ)
    {i j : Fin r} (hij : i ≠ j) (x : V) :
    hρ.differential (Matrix.single i j 1) x = 0 ↔
      ∀ t : ℂ, ρ (transvectionUnit hij t) x = x := by
  refine ⟨fun hx t => ?_, hρ.differential_single_apply_eq_zero hij⟩
  let : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
  let : Module ℚ V := Module.compHom _ (algebraMap ℚ ℂ)
  let : IsScalarTower ℚ (Module.End ℂ V) V := ⟨fun _ _ _ => rfl⟩
  let D := t • hρ.differential (Matrix.single i j 1)
  obtain ⟨hn, he⟩ := branchingTransvectionExp hρ hij t
  change IsNilpotent D at hn
  change ρ (transvectionUnit hij t) = IsNilpotent.exp D at he
  have hd : D ^ 1 • x = 0 := by
    change (D ^ 1) x = 0
    rw [pow_one]
    simp [D, hx]
  rw [he]
  change IsNilpotent.exp D • x = x
  rw [IsNilpotent.exp_smul_eq_sum hd hn]
  simp

private theorem admissibleActInv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (g : G) (x : V) :
    ρ g⁻¹ (ρ g x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
  rfl

-- Every weight has the total of the top row. The central scalar action is determined
-- by its value on the given nonzero top vector, using irreducibility.
private theorem admissibleWeightTotal {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} [ρ.IsIrreducible]
    {γ l : Fin r → ℤ} {v x : V}
    (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ γ)
    (hx0 : x ≠ 0) (hx : x ∈ weightSpace ρ l) :
    (∑ i, l i) = ∑ i, γ i := by
  have hs (z : ℂˣ) :
      (z ^ (∑ i, l i) : ℂˣ) = z ^ (∑ i, γ i) := by
    let a : ℂ := ((z ^ (∑ i, γ i) : ℂˣ) : ℂ)
    let f : Module.End ℂ V := ρ (Matrix.GeneralLinearGroup.scalar (Fin r) z) - a • LinearMap.id
    have hf : ∀ g y, f (ρ g y) = ρ g (f y) := by
      intro g y
      have hc := congrArg (fun g' ↦ ρ g' y) (Matrix.GeneralLinearGroup.scalar_commute z g)
      simpa [f, map_mul, mul_apply_eq_comp] using hc
    let F := f.intertwiningMap_of_isIntertwiningMap ρ ρ hf
    have hvf : F v = 0 := by
      simpa [F, f, a] using sub_eq_zero.mpr (apply_scalar_of_mem_weightSpace hv z)
    have hF : F = 0 := (Representation.IsIrreducible.injective_or_eq_zero F).resolve_left
      fun hinj => hv0 (hinj (hvf.trans (map_zero F).symm))
    have he : ρ (Matrix.GeneralLinearGroup.scalar (Fin r) z) x = a • x := by
      simpa [F, f, sub_eq_zero] using DFunLike.congr_fun hF x
    rw [apply_scalar_of_mem_weightSpace hx z] at he
    exact Units.ext ((smul_left_injective ℂ hx0) he)
  have hchar : weightChar ℂ (fun _ : Fin 1 => ∑ i, l i) =
      weightChar ℂ (fun _ : Fin 1 => ∑ i, γ i) := by
    apply DFunLike.ext
    intro t
    simpa only [weightChar_apply, torusCharacter_def, Fin.prod_univ_one] using hs (t 0)
  exact congrFun (weightChar_injective hchar) (0 : Fin 1)

-- Diagonal eigenvalues on the retained coordinates specify every nonzero torus
-- component there. Subtracting their sum from the total specifies the omitted entry.
private theorem admissibleWeightFromDiagonals {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (r + 1)) ℂ) V} [ρ.IsIrreducible]
    (hρ : IsRationalRep ρ) {γ : Fin (r + 1) → ℤ} {v : V}
    (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ γ)
    (σ : Equiv.Perm (Fin (r + 1))) (μ : Fin r → ℤ) (x : V)
    (hx : ∀ i : Fin r,
      hρ.differential (Matrix.single (σ i.succ) (σ i.succ) 1) x = (μ i : ℂ) • x) :
    x ∈ weightSpace ρ (Fin.cons ((∑ i, γ i) - ∑ i, μ i) μ ∘ σ.symm) := by
  classical
  let M (l : Fin (r + 1) → ℤ) := weightSpace ρ l
  let : DirectSum.Decomposition M := hρ.isInternal_weightSpace.chooseDecomposition
  let e := DirectSum.decomposeLinearEquiv M
  let ν : Fin (r + 1) → ℤ := Fin.cons ((∑ i, γ i) - ∑ i, μ i) μ ∘ σ.symm
  let proj (l : Fin (r + 1) → ℤ) : V →ₗ[ℂ] M l :=
    (DFinsupp.lapply l).comp e.toLinearMap
  have hcomponent (l : Fin (r + 1) → ℤ) (i : Fin r) :
      (l (σ i.succ) : ℂ) • proj l x = (μ i : ℂ) • proj l x := by
    let D := hρ.differential (Matrix.single (σ i.succ) (σ i.succ) 1)
    have hcomm : (proj l).comp D = (l (σ i.succ) : ℂ) • proj l := by
      apply DirectSum.decompose_lhom_ext M
      intro u
      ext y : 1
      have hD : D y = (u (σ i.succ) : ℂ) • (y : V) :=
        hρ.differential_single_self_apply_of_mem_weightSpace y.property (σ i.succ)
      change proj l (D y) = (l (σ i.succ) : ℂ) • proj l y
      rw [hD, map_smul]
      by_cases hu : u = l
      · subst u
        rfl
      · have hz : proj l y = 0 := by
          change e y l = 0
          simp [e, DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe,
            DirectSum.of_apply, hu]
        rw [hz, smul_zero, smul_zero]
    have h := LinearMap.congr_fun hcomm x
    change proj l (D x) = (l (σ i.succ) : ℂ) • proj l x at h
    rw [show D x = (μ i : ℂ) • x from hx i, map_smul] at h
    exact h.symm
  have hz (l : Fin (r + 1) → ℤ) (hl : l ≠ ν) : proj l x = 0 := by
    by_contra hn
    have htail (i : Fin r) : l (σ i.succ) = μ i :=
      Int.cast_injective ((smul_left_injective ℂ hn) (hcomponent l i))
    have htotal := admissibleWeightTotal hv0 hv
      (show (proj l x : V) ≠ 0 from fun h => hn (Subtype.ext h)) (proj l x).property
    rw [← Equiv.sum_comp σ l, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => htail i] at htotal
    apply hl
    funext i
    obtain ⟨j, rfl⟩ := σ.surjective i
    change l (σ j) = (Fin.cons ((∑ i, γ i) - ∑ i, μ i) μ : Fin (r + 1) → ℤ) (σ.symm (σ j))
    rw [σ.symm_apply_apply]
    cases j using Fin.cases with
    | zero =>
      change l (σ 0) = (∑ i, γ i) - ∑ i, μ i
      exact eq_sub_of_add_eq htotal
    | succ i => exact htail i
  have he : e x = DirectSum.lof ℂ _ (fun l => ↥(M l)) ν (proj ν x) := by
    apply DFinsupp.ext
    intro l
    change proj l x = DirectSum.lof ℂ _ (fun l => ↥(M l)) ν (proj ν x) l
    by_cases hl : l = ν
    · subst l
      simp [DirectSum.lof_eq_of]
    · rw [hz l hl]
      simp [DirectSum.lof_eq_of, DirectSum.of_apply, Ne.symm hl]
  have he' := congrArg e.symm he
  rw [LinearEquiv.symm_apply_apply] at he'
  change x = (DirectSum.decomposeLinearEquiv M).symm
    (DirectSum.lof ℂ _ (fun l => ↥(M l)) ν (proj ν x)) at he'
  rw [DirectSum.decomposeLinearEquiv_symm_lof] at he'
  exact he'.symm ▸ (proj ν x).property

end
section
open TauCeti Representation
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem admissibleRotateCastSucc {r : ℕ} (i : Fin r) :
    finRotate (r + 1) i.castSucc = i.succ := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne, Fin.val_succ, Fin.val_castSucc]

private theorem admissibleBlockRoot {r : ℕ} {i j : Fin r} (hij : i ≠ j) (t : ℂ) :
    glBlockSucc ℂ r (transvectionUnit hij t) =
      transvectionUnit (i := i.castSucc) (j := j.castSucc)
        (fun h => hij (Fin.castSucc_inj.mp h)) t := by
  apply Units.ext
  rw [coe_glBlockSucc, coe_transvectionUnit, coe_transvectionUnit]
  ext a b
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => simp [Matrix.transvection]
    | cast b => simp [Matrix.transvection,
        (Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last b).ne.symm]
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp [Matrix.transvection, (Fin.castSucc_lt_last j).ne]
    | cast b => simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply]

-- The same cycle as in the article before (1) identifies the source Levi
-- with the standard block. Its weight and upper roots match in order.
private theorem admissiblePullBackToBlock {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin (r + 1)) ℂ) V}
    (hρ : IsRationalRep ρ) {x : V} (hx0 : x ≠ 0)
    (μ : Fin r → ℤ) (a : ℤ) (hx : x ∈ weightSpace ρ (Fin.cons a μ))
    (hroot : ∀ (i j : Fin r), i < j →
      hρ.differential (Matrix.single i.succ j.succ 1) x = 0) :
    ∃ y : V, y ≠ 0 ∧ y ∈ weightSpace (ρ.comp (glBlockSucc ℂ r)) μ ∧
      ∀ (i j : Fin r) (hij : i < j) (t : ℂ),
        ρ (glBlockSucc ℂ r (transvectionUnit hij.ne t)) y = y := by
  let σ := finRotate (r + 1)
  let g : GL (Fin (r + 1)) ℂ := permutationGL (k := ℂ) σ
  let y := ρ g⁻¹ x
  have hy : ρ g y = x := by simp [y]
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact hx0 hy.symm
  have hrow : Fin.snoc μ a ∘ ⇑σ⁻¹ = Fin.cons a μ := by
    funext i
    cases i using Fin.cases with
    | zero =>
      have h : σ.symm 0 = Fin.last r := σ.symm_apply_eq.mpr finRotate_last.symm
      simp [h]
    | succ i =>
      have h : σ.symm i.succ = i.castSucc :=
        σ.symm_apply_eq.mpr (admissibleRotateCastSucc i).symm
      simp [h]
  have hw : y ∈ weightSpace ρ (Fin.snoc μ a) := by
    apply (mem_weightSpace_comp_perm_iff ρ σ (Fin.snoc μ a) y).mp
    change ρ g y ∈ weightSpace ρ (Fin.snoc μ a ∘ ⇑σ⁻¹)
    rw [hy, hrow]
    exact hx
  refine ⟨y, hy0, ?_, ?_⟩
  · rw [mem_weightSpace_iff]
    intro t
    change ρ (glBlockSucc ℂ r (diagGL t)) y = _
    rw [glBlockSucc_diagGL, apply_of_mem_weightSpace hw]
    congr 1
    simp [weightChar_apply, torusCharacter_def, Fin.prod_univ_castSucc]
  · intro i j hij t
    have hij' : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr hij
    have hconj : transvectionUnit hij'.ne t * g =
        g * glBlockSucc ℂ r (transvectionUnit hij.ne t) := by
      have hi : σ.symm i.succ = i.castSucc := σ.symm_apply_eq.mpr
        (admissibleRotateCastSucc i).symm
      have hj : σ.symm j.succ = j.castSucc := σ.symm_apply_eq.mpr
        (admissibleRotateCastSucc j).symm
      apply inv_mul_eq_iff_eq_mul.mp
      rw [← mul_assoc, admissibleBlockRoot]
      simp [g, hi, hj]
    have he := congrArg (fun u => ρ u y) hconj
    simp only [map_mul, mul_apply_eq_comp, hy] at he
    rw [(admissibleRootFixed hρ hij'.ne x).mp (hroot i j hij) t, ← hy] at he
    simpa only [admissibleActInv] using (congrArg (ρ g⁻¹) he).symm

-- An actual summand of the checked branching rule must contain a nonzero
-- projection of the highest vector. Irreducibility identifies its top row.
private theorem admissibleWeylBlockInterlaces {r : ℕ}
    (top : DominantWeight (r + 1)) (μ : Fin r → ℤ)
    {x : ↥(weylModuleOfShape ℂ (r + 1) top.detShiftShape).toSubmodule}
    (hx0 : x ≠ 0) (hx : x ∈ weightSpace
      ((rationalWeylRep ℂ (r + 1) top).comp (glBlockSucc ℂ r)) μ)
    (hr : ∀ (i j : Fin r) (hij : i < j) (t : ℂ),
      rationalWeylRep ℂ (r + 1) top (glBlockSucc ℂ r (transvectionUnit hij.ne t)) x = x) :
    Interlaces top.1 μ := by
  classical
  let I := ↥(interlacingWeights top)
  let M (a : I) := ↥(weylModuleOfShape ℂ r (a : DominantWeight r).detShiftShape).toSubmodule
  let _ (a : I) : AddCommGroup (M a) := inferInstanceAs
    (AddCommGroup ↥(weylModuleOfShape ℂ r (a : DominantWeight r).detShiftShape).toSubmodule)
  let σ (a : I) : Representation ℂ (GL (Fin r) ℂ) (M a) := rationalWeylRep ℂ r a
  let τ := (rationalWeylRep ℂ (r + 1) top).comp (glBlockSucc ℂ r)
  obtain ⟨e⟩ := nonempty_equiv_rationalWeylRep_comp_glBlockSucc r top
  have f : Representation.Equiv τ (Representation.directSum σ) := e
  have hcoord (g : GL (Fin r) ℂ) (a : I) :
      f (τ g x) a = σ a g (f x a) := by
    have h := LinearMap.congr_fun (f.toIntertwiningMap.isIntertwining' g) x
    change f (τ g x) = (Representation.directSum σ g) (f x) at h
    rw [h]
    simp [Representation.directSum]
  obtain ⟨a, ha⟩ : ∃ a : I, f x a ≠ 0 := by
    by_contra! h
    apply hx0
    apply f.injective
    rw [map_zero]
    apply DFinsupp.ext
    intro a
    simpa only [Representation.Equiv.toLinearEquiv_apply,
      Representation.Equiv.coe_toIntertwiningMap, DFinsupp.zero_apply] using h a
  have hw : f x a ∈ weightSpace (σ a) μ := by
    rw [mem_weightSpace_iff]
    intro t
    rw [← hcoord, apply_of_mem_weightSpace hx, map_smul, DFinsupp.smul_apply]
  have hroot (i j : Fin r) (hij : i < j) (t : ℂ) :
      σ a (transvectionUnit hij.ne t) (f x a) = f x a := by
    rw [← hcoord]
    exact congrArg (fun y => f y a) (hr i j hij t)
  let l : DominantWeight r := a
  let _ : (σ a).IsIrreducible := isIrreducible_rationalWeylRep ℂ r l
  have hσ : IsRationalRep (σ a) := isRationalRep_rationalWeylRep r l
  have htop : weightSpace (σ a) l.1 ≠ ⊥ := weightSpace_rationalWeylRep_self_ne_bot ℂ l
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop
  let _ := LieRingModule.compLieHom (M a) hσ.differential
  let _ := LieModule.compLieHom (M a) hσ.differential
  let : LieModule.IsIrreducible ℂ (Matrix (Fin r) (Fin r) ℂ) (M a) :=
    hσ.isIrreducible_differential
  have hu' := hσ.isGlHighestWeightVector_differential hu0 hu
    (fun i j hij t => rationalWeylRep_apply_transvectionUnit_eq_self l hij hu t)
  have hw' := hσ.isGlHighestWeightVector_differential ha hw hroot
  have heq : μ = l.1 := funext fun i =>
    Int.cast_injective (congrFun (hu'.weight_eq_of_isIrreducible hw') i)
  rw [heq]
  exact mem_interlacingWeights.mp a.property

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 3500000 in
private theorem admissibleBlockInterlaces {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (r + 1)) ℂ) V} [ρ.IsIrreducible]
    (hρ : IsRationalRep ρ) {γ : Fin (r + 1) → ℤ} (hγ : Antitone γ)
    {v : V} (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ γ)
    (hrv : ∀ (i j : Fin (r + 1)) (hij : i < j) (t : ℂ),
      ρ (transvectionUnit hij.ne t) v = v)
    (μ : Fin r → ℤ) {y : V} (hy0 : y ≠ 0)
    (hy : y ∈ weightSpace (ρ.comp (glBlockSucc ℂ r)) μ)
    (hry : ∀ (i j : Fin r) (hij : i < j) (t : ℂ),
      ρ (glBlockSucc ℂ r (transvectionUnit hij.ne t)) y = y) :
    Interlaces γ μ := by
  let top : DominantWeight (r + 1) := ⟨γ, hγ⟩
  let M := ↥(weylModuleOfShape ℂ (r + 1) top.detShiftShape).toSubmodule
  let _ : AddCommGroup M := inferInstanceAs
    (AddCommGroup ↥(weylModuleOfShape ℂ (r + 1) top.detShiftShape).toSubmodule)
  let σ : Representation ℂ (GL (Fin (r + 1)) ℂ) M := rationalWeylRep ℂ (r + 1) top
  let _ : Representation.IsIrreducible (V := M) σ := isIrreducible_rationalWeylRep ℂ (r + 1) top
  have hσ : IsRationalRep σ := isRationalRep_rationalWeylRep (r + 1) top
  have htop : weightSpace σ top.1 ≠ ⊥ := weightSpace_rationalWeylRep_self_ne_bot ℂ top
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (R := ℂ) (M := M) htop
  obtain ⟨e⟩ := hρ.nonempty_equiv_of_highestWeightVector (V := M) (σ := σ)
    hσ hv0 hv hrv hu0 hu (fun i j hij t => rationalWeylRep_apply_transvectionUnit_eq_self top hij hu t)
  have hmap (g : GL (Fin (r + 1)) ℂ) : e (ρ g y) = σ g (e y) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) y
  apply admissibleWeylBlockInterlaces top μ (x := e y)
  · exact fun h => hy0 (e.injective (h.trans (map_zero e).symm))
  · rw [mem_weightSpace_iff]
    intro t
    change σ (glBlockSucc ℂ r (diagGL t)) (e y) = _
    rw [← hmap, show ρ (glBlockSucc ℂ r (diagGL t)) y = _ from apply_of_mem_weightSpace hy t,
      map_smul]
  · intro i j hij t
    change σ (glBlockSucc ℂ r (transvectionUnit hij.ne t)) (e y) = e y
    rw [← hmap, hry i j hij]

end
section
open TauCeti Representation
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem admissibleWeylWeight {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin r) ℂ) V) {i j : Fin r} (hij : i ≠ j)
    {l : Fin r → ℤ} {x : V} (hx : x ∈ weightSpace ρ l) :
    ρ (transvectionWeylElement hij) x ∈ weightSpace ρ (l ∘ Equiv.swap i j) := by
  let g : GL (Fin r) ℂ := transvectionWeylElement hij
  rw [mem_weightSpace_iff]
  intro t
  have hconj : diagGL t * g = g * diagGL (t ∘ Equiv.swap i j) := by
    apply inv_mul_eq_iff_eq_mul.mp
    rw [← mul_assoc]
    simpa only [g, transvectionWeylElement_inv, Equiv.swap_comm j i] using
      (transvectionWeylElement_mul_diagGL_mul_inv hij.symm t)
  change ρ (diagGL t) (ρ g x) = _
  rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp,
    apply_of_mem_weightSpace hx, map_smul]
  rw [show (⇑(Equiv.swap i j) : Fin r → Fin r) =
    ⇑((Equiv.swap i j)⁻¹ : Equiv.Perm (Fin r)) from rfl, weightChar_comp_perm]
  rfl

private theorem admissibleTailNeOne {n : ℕ} (j : Fin n) :
    j.succ.succ ≠ (1 : Fin (n + 2)) := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_succ, Fin.val_one] at h'
  omega

private theorem admissibleSwapSucc {n : ℕ} (i : Fin (n + 1)) :
    Equiv.swap (1 : Fin (n + 2)) 0 i.succ = (1 : Fin (n + 2)).succAbove i := by
  cases i using Fin.cases with
  | zero => simp [Fin.succ_zero_eq_one]
  | succ j =>
    rw [Fin.one_succAbove_succ, Equiv.swap_apply_of_ne_of_ne
      (admissibleTailNeOne j) (Fin.succ_ne_zero _)]

-- Page 4 transports the highest equations by the signed Weyl matrix.
-- In the direction from the Levi omitting 1 to the Levi omitting 0, the
-- sole shared-index positive root is E_{0,j}, and its parameter is unchanged.
private theorem admissibleWeylRoots {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (n + 2)) ℂ) V} (hρ : IsRationalRep ρ) (x : V) :
    let g : GL (Fin (n + 2)) ℂ :=
      transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
    (∀ i j : Fin (n + 1), i < j →
      hρ.differential (Matrix.single ((1 : Fin (n + 2)).succAbove i)
        ((1 : Fin (n + 2)).succAbove j) 1) x = 0) ↔
    (∀ i j : Fin (n + 1), i < j →
      hρ.differential (Matrix.single i.succ j.succ 1) (ρ g x) = 0) := by
  let h10 : (1 : Fin (n + 2)) ≠ 0 := Ne.symm Fin.zero_ne_one
  let g : GL (Fin (n + 2)) ℂ := transvectionWeylElement h10
  let f := (1 : Fin (n + 2)).succAbove
  have hne (i j : Fin (n + 1)) (hij : i < j) : f i ≠ f j :=
    fun h => hij.ne (Fin.succAbove_right_injective h)
  have he (i j : Fin (n + 1)) (hij : i < j) (t : ℂ) :
      g * transvectionUnit (hne i j hij) t * g⁻¹ =
        transvectionUnit (Fin.succ_lt_succ_iff.mpr hij).ne t := by
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        simpa only [g, f, Fin.one_succAbove_zero, Fin.one_succAbove_succ,
          Fin.succ_zero_eq_one, transvectionWeylElement_inv] using
            (transvectionWeylElement_mul_transvectionUnit_mul_inv_left (A := ℂ)
              h10 (Fin.succ_ne_zero j.succ).symm (admissibleTailNeOne j).symm t)
      | succ i =>
        have h : i.succ.succ ≠ j.succ.succ := (Fin.succ_lt_succ_iff.mpr hij).ne
        simpa only [g, f, Fin.one_succAbove_succ, transvectionWeylElement_inv] using
          (transvectionWeylElement_mul_transvectionUnit_mul_inv_of_ne (A := ℂ)
            h10 h (Fin.succ_ne_zero i.succ).symm (admissibleTailNeOne j)
            (admissibleTailNeOne i).symm (Fin.succ_ne_zero j.succ) t)
  have hfix (i j : Fin (n + 1)) (hij : i < j) (t : ℂ) :
      ρ (transvectionUnit (hne i j hij) t) x = x ↔
      ρ (transvectionUnit (Fin.succ_lt_succ_iff.mpr hij).ne t) (ρ g x) = ρ g x := by
    have h := congrArg (fun u : GL (Fin (n + 2)) ℂ => ρ (u * g) x) (he i j hij t)
    simp only [mul_assoc, inv_mul_cancel, mul_one, map_mul, mul_apply_eq_comp] at h
    rw [← h]
    exact ⟨congrArg (ρ g), fun hx => by
      simpa only [admissibleActInv] using congrArg (ρ g⁻¹) hx⟩
  change (∀ i j : Fin (n + 1), i < j →
    hρ.differential (Matrix.single (f i) (f j) 1) x = 0) ↔
    (∀ i j : Fin (n + 1), i < j →
      hρ.differential (Matrix.single i.succ j.succ 1) (ρ g x) = 0)
  constructor
  · intro hx i j hij
    apply (admissibleRootFixed hρ (Fin.succ_lt_succ_iff.mpr hij).ne (ρ g x)).mpr
    intro t
    exact (hfix i j hij t).mp ((admissibleRootFixed hρ (hne i j hij) x).mp (hx i j hij) t)
  · intro hx i j hij
    apply (admissibleRootFixed hρ (hne i j hij) x).mpr
    intro t
    exact (hfix i j hij t).mpr
      ((admissibleRootFixed hρ (Fin.succ_lt_succ_iff.mpr hij).ne (ρ g x)).mp (hx i j hij) t)

end

theorem AdmissibleBranchParameters : (
∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  let axis₀ : Fin (n + 2) := 0
  let axis₁ : Fin (n + 2) := 1
  let F := dE axis₁ axis₀
  let E := dE axis₀ axis₁
  let _H := dE axis₀ axis₀ - dE axis₁ axis₁
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show axis₁ ≠ axis₀ from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j))) →
  let p := γ axis₀ - γ axis₁
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S := Finset.sum Finset.univ s
  let k := p - S
  let bTail : Fin n → Int := fun j => γ axis₁ - c j + (Int.ofNat j.val + 2)
  let aTail : Fin n → Int := fun j => bTail j + s j
  0 ≤ k →
  let leviWeight : Int → Fin (n + 1) → Int := fun A => Fin.cons A c
  let omittedWeight : Int → Int := fun A => γ axis₀ - S - (A - γ axis₁)
  let sourceWeight : Int → Fin (n + 2) → Int :=
    fun B => Fin.cons (omittedWeight B) (leviWeight B)
  let targetWeight : Int → Fin (n + 2) → Int :=
    fun D => Fin.cons D (Fin.cons (omittedWeight D) c)
  let isLeviHighest : Fin (n + 2) → Int → V → Prop := fun omitted A v =>
    (∀ i : Fin (n + 1),
      dE (Fin.succAbove omitted i) (Fin.succAbove omitted i) v =
        (Int.cast (leviWeight A i) : Complex) • v) ∧
    (∀ i j : Fin (n + 1), i < j →
      dE (Fin.succAbove omitted i) (Fin.succAbove omitted j) v = 0)
  let occurs : Fin (n + 2) → Int → Prop :=
    fun omitted A => ∃ v : V, v ≠ 0 ∧ isLeviHighest omitted A v
  let rootWeight : Fin (n + 2) → Int := Fin.cons (-1) (Fin.cons 1 (fun _ : Fin n => 0))
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single axis₀ axis₀ 1 - Matrix.single axis₁ axis₁ 1 +
      Matrix.single axis₁ axis₀ 1 - Matrix.single axis₀ axis₁ 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n, 2 ≤ Int.ofNat j.val + 2 ∧ Int.ofNat j.val + 2 ≤ bTail j ∧
    aTail j = γ axis₁ - γ (Fin.succ (Fin.succ j)) + (Int.ofNat j.val + 2)) ∧
  (∀ A : Int,
    (TauCeti.Interlaces γ (leviWeight A) ↔ γ axis₁ ≤ A ∧ A ≤ γ axis₀) ∧
    (occurs axis₀ A ↔ TauCeti.Interlaces γ (leviWeight A)) ∧
    (occurs axis₁ A ↔ TauCeti.Interlaces γ (leviWeight A)) ∧
    (∀ v : V, isLeviHighest axis₀ A v → v ∈ TauCeti.weightSpace ρ (sourceWeight A)) ∧
    (∀ v : V, isLeviHighest axis₁ A v → v ∈ TauCeti.weightSpace ρ (targetWeight A))) ∧
  ∀ (B D h : Int),
    let b := B - γ axis₁
    let d := D - γ axis₁
    (occurs axis₀ B ∧ occurs axis₁ D ∧ 0 ≤ h ∧
      ∀ i : Fin (n + 2), targetWeight D i = sourceWeight B i + h * rootWeight i) ↔
    (0 ≤ b ∧ 0 ≤ d ∧ b + d ≤ k ∧ h = p - S - b - d)
) :=
(by
  classical
  intro n γ hγ hγnonneg V _ _ _ ρ hIrred hpoly htop form hsym hpos hunit
    dE hadj axis₀ axis₁ F E H gW W c hc p s S k bTail aTail hk
    leviWeight omittedWeight sourceWeight targetWeight isLeviHighest occurs rootWeight
  let _ := hIrred
  let hρ := TauCeti.IsPolynomialRep.isRationalRep hpoly
  -- Page 1 and the setup of (1) fix the Weyl word and the tail factors.
  obtain ⟨hmat, hW, htail, _⟩ :=
    InitialLeviHighestLine n γ hγ hγnonneg V ρ hIrred hpoly htop form hsym hpos hunit hadj c hc hk
  obtain ⟨v, hv0, hv, hvroot⟩ := htop
  -- The interlacing condition has one free entry. The remaining coordinates
  -- are exactly the tail inequalities in the hypotheses, also when n = 0.
  have rowInterlaces (A : ℤ) :
      TauCeti.Interlaces γ (leviWeight A) ↔ γ axis₁ ≤ A ∧ A ≤ γ axis₀ := by
    rw [TauCeti.interlaces_iff]
    constructor
    · intro hrow
      exact (hrow 0).symm
    · intro hrow i
      cases i using Fin.cases with
      | zero => exact hrow.symm
      | succ j => exact hc j
  have omittedTotal (A : ℤ) : (∑ i, γ i) - (∑ i, leviWeight A i) = omittedWeight A := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i : Fin (n + 1) => γ i.succ),
      Fin.sum_univ_succ (leviWeight A)]
    change γ 0 + (γ 1 + ∑ i : Fin n, γ i.succ.succ) -
      (A + ∑ i : Fin n, c i) =
      γ 0 - (∑ i : Fin n, (c i - γ i.succ.succ)) - (A - γ 1)
    rw [Finset.sum_sub_distrib]
    omega
  have sourceMem (A : ℤ) (x : V) (hx : isLeviHighest axis₀ A x) :
      x ∈ TauCeti.weightSpace ρ (sourceWeight A) := by
    have hw := admissibleWeightFromDiagonals hρ hv0 hv (Equiv.refl _) (leviWeight A) x hx.1
    rw [omittedTotal A] at hw
    exact hw
  have sourceOccurs (A : ℤ) : occurs axis₀ A ↔ TauCeti.Interlaces γ (leviWeight A) := by
    constructor
    · rintro ⟨x, hx0, hx⟩
      -- For the converse, pull back the highest vector through the cycle
      -- preceding (1), and apply the exhaustive block branching rule.
      obtain ⟨y, hy0, hy, hyroot⟩ := admissiblePullBackToBlock hρ hx0
        (leviWeight A) (omittedWeight A) (sourceMem A x hx) hx.2
      exact admissibleBlockInterlaces hρ hγ hv0 hv hvroot _ hy0 hy hyroot
    · intro hrow
      obtain ⟨x, hx0, hx⟩ :=
        branchingLeviHighestLineOfInterlaces hρ hγ hv0 hv hvroot (leviWeight A) hrow
      obtain ⟨hw, hr⟩ := (hx x).mp (Submodule.mem_span_singleton_self x)
      rw [omittedTotal A] at hw
      refine ⟨x, hx0, ?_, ?_⟩
      · intro i
        exact hρ.differential_single_self_apply_of_mem_weightSpace hw i.succ
      · intro i j hij
        exact hr i.succ j.succ (Fin.succ_ne_zero i) (Fin.succ_lt_succ_iff.mpr hij)
  let σ := Equiv.swap (1 : Fin (n + 2)) 0
  have swapWeight (A : ℤ) : sourceWeight A ∘ σ = targetWeight A := by
    funext i
    cases i using Fin.cases with
    | zero => simp [σ, sourceWeight, targetWeight, leviWeight]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [σ, sourceWeight, targetWeight, leviWeight, Fin.succ_zero_eq_one]
      | succ j =>
        simp [σ, sourceWeight, targetWeight, leviWeight, Equiv.swap_apply_of_ne_of_ne
          (admissibleTailNeOne j) (Fin.succ_ne_zero j.succ)]
  have swapBackWeight (A : ℤ) : targetWeight A ∘ σ = sourceWeight A := by
    funext i
    have e := congrFun (swapWeight A) (σ i)
    change sourceWeight A (σ (σ i)) = targetWeight A (σ i) at e
    simpa [σ] using e.symm
  have targetAt (A : ℤ) (i : Fin (n + 1)) :
      targetWeight A ((1 : Fin (n + 2)).succAbove i) = leviWeight A i := by
    rw [← admissibleSwapSucc i, ← swapWeight A]
    change sourceWeight A (σ (σ i.succ)) = leviWeight A i
    simp [σ, sourceWeight]
  have targetMem (A : ℤ) (x : V) (hx : isLeviHighest axis₁ A x) :
      x ∈ TauCeti.weightSpace ρ (targetWeight A) := by
    have hw := admissibleWeightFromDiagonals hρ hv0 hv σ (leviWeight A) x (by
      intro i
      change dE (σ i.succ) (σ i.succ) x = (leviWeight A i : ℂ) • x
      rw [admissibleSwapSucc]
      exact hx.1 i)
    rw [omittedTotal A] at hw
    change x ∈ TauCeti.weightSpace ρ (sourceWeight A ∘ σ) at hw
    rwa [swapWeight A] at hw
  -- Page 4 uses W to move source lines to target lines. For these equations
  -- we use conjugation in the opposite direction and pull back along W⁻¹.
  have targetOccurs (A : ℤ) : occurs axis₁ A ↔ TauCeti.Interlaces γ (leviWeight A) := by
    rw [← sourceOccurs A]
    constructor
    · rintro ⟨x, hx0, hx⟩
      have hw := admissibleWeylWeight ρ (Ne.symm Fin.zero_ne_one) (targetMem A x hx)
      change ρ gW x ∈ TauCeti.weightSpace ρ (targetWeight A ∘ σ) at hw
      rw [swapBackWeight A] at hw
      refine ⟨ρ gW x, ?_, ?_, (admissibleWeylRoots hρ x).mp hx.2⟩
      · intro e
        apply hx0
        simpa only [admissibleActInv, map_zero] using congrArg (ρ gW⁻¹) e
      · intro i
        exact hρ.differential_single_self_apply_of_mem_weightSpace hw i.succ
    · rintro ⟨y, hy0, hy⟩
      let x := ρ gW⁻¹ y
      have hxy : ρ gW x = y := by
        simpa only [inv_inv] using admissibleActInv ρ gW⁻¹ y
      have hw := admissibleWeylWeight ρ Fin.zero_ne_one (sourceMem A y hy)
      rw [← TauCeti.transvectionWeylElement_inv (Ne.symm Fin.zero_ne_one), Equiv.swap_comm 0 1] at hw
      change x ∈ TauCeti.weightSpace ρ (sourceWeight A ∘ σ) at hw
      rw [swapWeight A] at hw
      refine ⟨x, ?_, ?_, (admissibleWeylRoots hρ x).mpr ?_⟩
      · intro e
        rw [e, map_zero] at hxy
        exact hy0 hxy.symm
      · intro i
        have he := hρ.differential_single_self_apply_of_mem_weightSpace hw
          ((1 : Fin (n + 2)).succAbove i)
        rwa [targetAt A i] at he
      · intro i j hij
        change dE i.succ j.succ (ρ gW x) = 0
        rw [hxy]
        exact hy.2 i j hij
  refine ⟨hmat, hW, htail, ?_, ?_⟩
  · intro A
    exact ⟨rowInterlaces A, sourceOccurs A, targetOccurs A, sourceMem A, targetMem A⟩
  -- The converse after (6), evaluated on coordinates 0 and 1.
  · intro B D h b d
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hc j).2
    constructor
    · rintro ⟨hB, hD, hh, hshift⟩
      have hB₁ := ((rowInterlaces B).mp ((sourceOccurs B).mp hB)).1
      have hD₁ := ((rowInterlaces D).mp ((targetOccurs D).mp hD)).1
      have h0 := hshift 0
      change D = (γ axis₀ - S - (B - γ axis₁)) + h * (-1) at h0
      exact ⟨by omega, by omega, by omega, by omega⟩
    · rintro ⟨hb, hd, hbd, hh⟩
      have hB : γ axis₁ ≤ B ∧ B ≤ γ axis₀ := ⟨by omega, by omega⟩
      have hD : γ axis₁ ≤ D ∧ D ≤ γ axis₀ := ⟨by omega, by omega⟩
      refine ⟨(sourceOccurs B).mpr ((rowInterlaces B).mpr hB),
        (targetOccurs D).mpr ((rowInterlaces D).mpr hD), by omega, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        change D = (γ axis₀ - S - (B - γ axis₁)) + h * (-1)
        omega
      | succ i =>
        cases i using Fin.cases with
        | zero =>
          change γ axis₀ - S - (D - γ axis₁) = B + h * 1
          omega
        | succ i =>
          change c i = c i + h * 0
          simp)
