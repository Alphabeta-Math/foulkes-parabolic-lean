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

private theorem initialScalarAction {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} [ρ.IsIrreducible]
    {γ : Fin r → ℤ} {v : V} (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ γ)
    (z : ℂˣ) (x : V) :
    ρ (Matrix.GeneralLinearGroup.scalar (Fin r) z) x =
      ((z ^ (∑ i, γ i) : ℂˣ) : ℂ) • x := by
  let a : ℂ := ((z ^ (∑ i, γ i) : ℂˣ) : ℂ)
  let f : Module.End ℂ V := ρ (Matrix.GeneralLinearGroup.scalar (Fin r) z) - a • LinearMap.id
  have hf : ∀ g y, f (ρ g y) = ρ g (f y) := by
    intro g y
    have hc := congrArg (fun g' ↦ ρ g' y) (Matrix.GeneralLinearGroup.scalar_commute z g)
    simpa [f, map_mul, mul_apply_eq_comp] using hc
  let F := f.intertwiningMap_of_isIntertwiningMap ρ ρ hf
  have hvf : F v = 0 := by
    have h := apply_scalar_of_mem_weightSpace hv z
    simpa [F, f, a] using sub_eq_zero.mpr h
  have hF : F = 0 := (Representation.IsIrreducible.injective_or_eq_zero F).resolve_left
    fun hinj => hv0 (hinj (hvf.trans (map_zero F).symm))
  have h := DFunLike.congr_fun hF x
  simpa [F, f, a, sub_eq_zero] using h

private theorem initialBlockWeight {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (r+1)) ℂ) V} [ρ.IsIrreducible]
    {γ : Fin (r+1) → ℤ} {v : V} (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ γ)
    (μ : Fin r → ℤ) (x : V) :
    x ∈ weightSpace (ρ.comp (glBlockSucc ℂ r)) μ ↔
      x ∈ weightSpace ρ (Fin.snoc μ ((∑ i, γ i) - (∑ i, μ i))) := by
  let b := (∑ i, γ i) - (∑ i, μ i)
  have char_snoc (t : Fin (r+1) → ℂˣ) :
      weightChar ℂ (Fin.snoc μ b) t =
        (∏ i : Fin r, t i.castSucc ^ μ i) * t (Fin.last r) ^ b := by
    rw [weightChar_apply, torusCharacter_def, Fin.prod_univ_castSucc]
    simp
  constructor
  · intro hx
    apply (mem_weightSpace_iff _ _ _).mpr
    intro t
    let z := t (Fin.last r)
    let s : Fin r → ℂˣ := fun i => t i.castSucc / z
    have ht : t = (Fin.snoc s 1) * (fun _ => z) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [z]
      | cast i => simp [s]
    have hdiag : diagGL t = glBlockSucc ℂ r (diagGL s) *
        Matrix.GeneralLinearGroup.scalar (Fin (r+1)) z := by
      rw [glBlockSucc_diagGL, ← diagGL_const, ← map_mul, ← ht]
    have hxs := apply_of_mem_weightSpace hx s
    change ρ (glBlockSucc ℂ r (diagGL s)) x = _ at hxs
    rw [hdiag, map_mul, mul_apply_eq_comp, initialScalarAction hv0 hv, map_smul, hxs,
      smul_smul]
    congr 1
    rw [← Units.val_mul]
    apply Units.ext_iff.mp
    rw [char_snoc, weightChar_apply, torusCharacter_def]
    simp only [s, div_zpow, Finset.prod_div_distrib, Finset.prod_zpow_eq_zpow_sum, b, z]
    simp only [zpow_sub, div_eq_mul_inv]
    ac_rfl
  · intro hx
    apply (mem_weightSpace_iff _ _ _).mpr
    intro t
    change ρ (glBlockSucc ℂ r (diagGL t)) x = _
    rw [glBlockSucc_diagGL, apply_of_mem_weightSpace hx, char_snoc]
    simp [weightChar_apply, torusCharacter_def]

private theorem initialFinRotateCastSucc {r : ℕ} (i : Fin r) :
    finRotate (r+1) i.castSucc = i.succ := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne, Fin.val_succ, Fin.val_castSucc]

private theorem initialBlockTransvection {r : ℕ} {i j : Fin r} (hij : i ≠ j) (t : ℂ) :
    glBlockSucc ℂ r (transvectionUnit hij t) =
      transvectionUnit (i := i.castSucc) (j := j.castSucc)
        (fun h => hij (Fin.castSucc_inj.mp h)) t := by
  apply Units.ext
  rw [coe_glBlockSucc, coe_transvectionUnit, coe_transvectionUnit]
  ext a b
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
    | cast b => simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply,
        (Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last b).ne.symm]
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply,
        (Fin.castSucc_lt_last j).ne]
    | cast b => simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply]

private theorem initialCycleHighest {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin (r+1)) ℂ) V) (x : V) :
    let g := permutationGL (k := ℂ) (finRotate (r+1))
    (∀ (i j : Fin r) (hij : i < j) (t : ℂ),
      ρ (glBlockSucc ℂ r (transvectionUnit hij.ne t)) x = x) ↔
    (∀ (i j : Fin (r+1)) (_hi : i ≠ 0) (hij : i < j) (t : ℂ),
      ρ (transvectionUnit hij.ne t) (ρ g x) = ρ g x) := by
  let σ := finRotate (r+1)
  let g : GL (Fin (r+1)) ℂ := permutationGL (k := ℂ) σ
  change (∀ (i j : Fin r) (hij : i < j) (t : ℂ), _) ↔
    (∀ (i j : Fin (r+1)) (hi : i ≠ 0) (hij : i < j) (t : ℂ),
      ρ (transvectionUnit hij.ne t) (ρ g x) = ρ g x)
  have hconj (i j : Fin r) (hij : i < j) (t : ℂ) :
      (transvectionUnit (Fin.succ_lt_succ_iff.mpr hij).ne t) * g =
        g * glBlockSucc ℂ r (transvectionUnit hij.ne t) := by
    have hi : σ.symm i.succ = i.castSucc := σ.symm_apply_eq.mpr (initialFinRotateCastSucc i).symm
    have hj : σ.symm j.succ = j.castSucc := σ.symm_apply_eq.mpr (initialFinRotateCastSucc j).symm
    apply inv_mul_eq_iff_eq_mul.mp
    rw [← mul_assoc, initialBlockTransvection]
    simp [g, hi, hj]
  have hpoint (i j : Fin r) (hij : i < j) (t : ℂ) :=
    congrArg (fun u => ρ u x) (hconj i j hij t)
  constructor
  · intro h i j hi hij t
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j =>
        have hh := hpoint i j (Fin.succ_lt_succ_iff.mp hij) t
        simp only [map_mul, mul_apply_eq_comp] at hh
        rw [hh, h i j (Fin.succ_lt_succ_iff.mp hij) t]
  · intro h i j hij t
    have hh := hpoint i j hij t
    simp only [map_mul, mul_apply_eq_comp] at hh
    have hz := (h i.succ j.succ (Fin.succ_ne_zero i) (Fin.succ_lt_succ_iff.mpr hij) t).symm.trans hh
    have hz' := congrArg (ρ g⁻¹) hz
    simpa only [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul, map_one, one_apply_eq_self] using hz'.symm

private theorem initialCycleWeight {r : ℕ} (μ : Fin r → ℤ) (b : ℤ) :
    (Fin.snoc μ b) ∘ (finRotate (r+1)).symm = Fin.cons b μ := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have h : (finRotate (r+1)).symm 0 = Fin.last r :=
      (finRotate (r+1)).symm_apply_eq.mpr finRotate_last.symm
    simp [h]
  | succ i =>
    have h : (finRotate (r+1)).symm i.succ = i.castSucc :=
      (finRotate (r+1)).symm_apply_eq.mpr (initialFinRotateCastSucc i).symm
    simp [h]

end
