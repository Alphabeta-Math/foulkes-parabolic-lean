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

section
open TauCeti Representation Finset
attribute [local instance 100] LieRing.ofAssociativeRing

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
-- component there. Subtracting their sum from the total specifies coordinate zero.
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
      omega
    | succ i => exact htail i
  have he : e x = DirectSum.lof ℂ _ (fun l => ↥(M l)) ν (proj ν x) := by
    ext l
    change proj l x = DirectSum.lof ℂ _ (fun l => ↥(M l)) ν (proj ν x) l
    by_cases hl : l = ν
    · subst l
      simp [DirectSum.lof_eq_of]
    · rw [hz l hl]
      simp [DirectSum.lof_eq_of, DirectSum.of_apply, hl, Ne.symm hl]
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
  have hy : ρ g y = x := by simp [y, admissibleActInv ρ g⁻¹ x]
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
    ext a
    exact h a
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
  letI := LieRingModule.compLieHom (M a) hσ.differential
  letI := LieModule.compLieHom (M a) hσ.differential
  letI : LieModule.IsIrreducible ℂ (Matrix (Fin r) (Fin r) ℂ) (M a) :=
    hσ.isIrreducible_differential
  have hu' := hσ.isGlHighestWeightVector_differential hu0 hu
    (fun i j hij t => rationalWeylRep_apply_transvectionUnit_eq_self l hij hu t)
  have hw' := hσ.isGlHighestWeightVector_differential ha hw hroot
  have heq : μ = l.1 := funext fun i =>
    Int.cast_injective (congrFun (hw'.weight_eq_of_isIrreducible hu') i)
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

private theorem admissibleTailNeOne {n : ℕ} (j : Fin n) :
    j.succ.succ ≠ (1 : Fin (n + 2)) := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_succ, Fin.val_one] at h'
  omega

private theorem admissibleSwapSucc {n : ℕ} (i : Fin (n + 1)) :
    Equiv.swap (1 : Fin (n + 2)) 0 i.succ = (1 : Fin (n + 2)).succAbove i := by
  cases i using Fin.cases with
  | zero => simp [Fin.succ_zero_eq_one, Fin.one_succAbove_zero]
  | succ j =>
    rw [Fin.one_succAbove_succ, Equiv.swap_apply_of_ne_of_ne
      (admissibleTailNeOne j) (Fin.succ_ne_zero _)]

-- Page 4 transports the highest equations by the signed Weyl matrix.
-- In the direction from the Levi omitting 1 to the Levi omitting 0, the
-- sole shared-index positive root is E_{0,j}, and its parameter is unchanged.
private theorem admissibleWeylRoots {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (n + 2)) ℂ) V} (hρ : IsRationalRep ρ) (x : V) :
    let g : GL (Fin (n + 2)) ℂ :=
      transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Fin.one_ne_zero)
    (∀ i j : Fin (n + 1), i < j →
      hρ.differential (Matrix.single ((1 : Fin (n + 2)).succAbove i)
        ((1 : Fin (n + 2)).succAbove j) 1) x = 0) ↔
    (∀ i j : Fin (n + 1), i < j →
      hρ.differential (Matrix.single i.succ j.succ 1) (ρ g x) = 0) := by
  let h10 : (1 : Fin (n + 2)) ≠ 0 := Fin.one_ne_zero
  let g : GL (Fin (n + 2)) ℂ := transvectionWeylElement h10
  let f := (1 : Fin (n + 2)).succAbove
  have hne (i j : Fin (n + 1)) (hij : i < j) : f i ≠ f j :=
    Fin.succAbove_right_injective _ |>.ne hij.ne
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
