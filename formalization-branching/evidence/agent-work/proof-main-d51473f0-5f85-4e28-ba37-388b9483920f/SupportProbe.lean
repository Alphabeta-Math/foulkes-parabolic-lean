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
import FoulkesBranching.BranchingRaisingCoefficient
import FoulkesBranching.BranchingStepNormRatio
import FoulkesBranching.RisingFactorial

namespace RootStringNormMomentsDetail

open TauCeti Representation
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped BigOperators

private theorem rotatedTop {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    {ρ : Representation Complex (GL (Fin (n + 2)) Complex) V}
    (hρ : IsRationalRep ρ) {γ : Fin (n + 2) → Int} {v : V}
    (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ γ)
    (hroot : ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (transvectionUnit hij.ne z) v = v) :
    let X := fun i j => hρ.differential (Matrix.single i j (1 : Complex))
    let axis : Fin (n + 2) → Fin (n + 2) := Fin.lastCases 0 Fin.succ
    ∃ top : V, top ≠ 0 ∧
      (∀ i, X (axis i) (axis i) top = (γ i : Complex) • top) ∧
      (∀ i j, i < j → X (axis i) (axis j) top = 0) := by
  let σ := finRotate (n + 2)
  let g := permutationGL (k := Complex) σ
  let top := ρ g v
  have haxis : (Fin.lastCases 0 Fin.succ : Fin (n + 2) → Fin (n + 2)) = σ := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [σ]
    | cast i =>
      apply Fin.ext
      simp only [Fin.lastCases_castSucc, Fin.val_succ, σ,
        coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne, Fin.val_castSucc]
  refine ⟨top, ?_, ?_, ?_⟩
  · intro ht
    apply hv0
    have h := congrArg (ρ g⁻¹) ht
    simpa only [top, map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self] using h
  · intro i
    have hwt := (mem_weightSpace_comp_perm_iff ρ σ γ v).mpr hv
    simpa [haxis, Function.comp_def] using
      hρ.differential_single_self_apply_of_mem_weightSpace hwt (σ i)
  · intro i j hij
    rw [haxis]
    apply hρ.differential_single_apply_eq_zero (σ.injective.ne hij.ne)
    intro z
    have hc :
        transvectionUnit (σ.injective.ne hij.ne) z * g = g * transvectionUnit hij.ne z := by
      apply inv_mul_eq_iff_eq_mul.mp
      rw [← mul_assoc]
      simp [g]
    have h := congrArg (fun u => ρ u v) hc
    simpa only [top, map_mul, mul_apply_eq_comp, hroot i j hij z] using h

private theorem weightFromLeviDiagonals {n : Nat} {V : Type*} [AddCommGroup V]
    [Module Complex V] {ρ : Representation Complex (GL (Fin (n + 2)) Complex) V}
    [ρ.IsIrreducible] (hρ : IsRationalRep ρ) {γ : Fin (n + 2) → Int}
    {v : V} (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ γ)
    (hroot : ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (transvectionUnit hij.ne z) v = v)
    (μ : Fin (n + 1) → Int) (x : V)
    (hx : ∀ i : Fin (n + 1), hρ.differential (Matrix.single i.succ i.succ 1) x =
      (μ i : Complex) • x) :
    x ∈ weightSpace ρ (Fin.cons ((∑ i, γ i) - ∑ i, μ i) μ) := by
  classical
  let ν : Fin (n + 2) → Int := Fin.cons ((∑ i, γ i) - ∑ i, μ i) μ
  let X := fun i : Fin (n + 2) => hρ.differential (Matrix.single i i (1 : Complex))
  let _ := LieRingModule.compLieHom V hρ.differential
  let _ := LieModule.compLieHom V hρ.differential
  let _ := hρ.isIrreducible_differential
  have hcentral : hρ.differential 1 x = (∑ i, (γ i : Complex)) • x := by
    simpa only [LieRingModule.compLieHom_apply, Module.End.lie_apply] using
      forall_one_lie_eq_sum_smul_of_isGlHighestWeightVector
        (hρ.isGlHighestWeightVector_differential hv0 hv hroot) x
  have hsum : (∑ i, X i x) = (∑ i, (γ i : Complex)) • x := by
    rw [← hcentral, ← Matrix.sum_single_one]
    simp only [map_sum, LinearMap.sum_apply, X]
  rw [Fin.sum_univ_succ, Finset.sum_congr rfl (fun i _ => hx i), ← Finset.sum_smul] at hsum
  have hdiag (i : Fin (n + 2)) : X i x = (ν i : Complex) • x := by
    cases i using Fin.cases with
    | zero =>
      change X 0 x = (((∑ i, γ i) - ∑ i, μ i : Int) : Complex) • x
      rw [Int.cast_sub, Int.cast_sum, Int.cast_sum, sub_smul]
      exact eq_sub_of_add_eq hsum
    | succ i => exact hx i
  let M (l : Fin (n + 2) → Int) := weightSpace ρ l
  let _ : DirectSum.Decomposition M := hρ.isInternal_weightSpace.chooseDecomposition
  let e := DirectSum.decomposeLinearEquiv M
  let proj (l : Fin (n + 2) → Int) : V →ₗ[Complex] M l :=
    (DFinsupp.lapply l).comp e.toLinearMap
  have hcomponent (l : Fin (n + 2) → Int) (i : Fin (n + 2)) :
      (l i : Complex) • proj l x = (ν i : Complex) • proj l x := by
    have hcomm : (proj l).comp (X i) = (l i : Complex) • proj l := by
      apply DirectSum.decompose_lhom_ext M
      intro u
      ext y : 1
      change proj l (X i y) = (l i : Complex) • proj l y
      rw [show X i y = (u i : Complex) • (y : V) from
        hρ.differential_single_self_apply_of_mem_weightSpace y.property i, map_smul]
      by_cases hu : u = l
      · subst u
        rfl
      · have hz : proj l y = 0 := by
          change e y l = 0
          simp [e, DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe,
            DirectSum.of_apply, hu]
        rw [hz, smul_zero, smul_zero]
    have h := LinearMap.congr_fun hcomm x
    change proj l (X i x) = (l i : Complex) • proj l x at h
    rw [hdiag i, map_smul] at h
    exact h.symm
  have hz (l : Fin (n + 2) → Int) (hl : l ≠ ν) : proj l x = 0 := by
    by_contra hn
    exact hl (funext fun i => Int.cast_injective
      ((smul_left_injective Complex hn) (hcomponent l i)))
  have he : e x = DirectSum.lof Complex _ (fun l => ↥(M l)) ν (proj ν x) := by
    apply DFinsupp.ext
    intro l
    change proj l x = DirectSum.lof Complex _ (fun l => ↥(M l)) ν (proj ν x) l
    by_cases hl : l = ν
    · subst l
      simp [DirectSum.lof_eq_of]
    · rw [hz l hl]
      simp [DirectSum.lof_eq_of, DirectSum.of_apply, Ne.symm hl]
  have he' := congrArg e.symm he
  rw [LinearEquiv.symm_apply_apply] at he'
  change x = (DirectSum.decomposeLinearEquiv M).symm
    (DirectSum.lof Complex _ (fun l => ↥(M l)) ν (proj ν x)) at he'
  rw [DirectSum.decomposeLinearEquiv_symm_lof] at he'
  exact he'.symm ▸ (proj ν x).property

private theorem stepFactor {n : Nat} (γ : Fin (n + 2) → Int) (c : Fin n → Int) (l : Nat) :
    (((γ 0 - (γ 1 + (l : Int))) *
      ∏ i : Fin (n + 1), (γ 1 + l - γ i.succ + (i.succ.val : Int)) : Int) : Real) /
      (∏ j : Fin n, ((γ 1 + l - c j + (j.succ.succ.val : Int) : Int) : Real)) =
    (((γ 0 - γ 1 : Int) : Real) - l) * ((l : Real) + 1) *
      ∏ j : Fin n, (((γ 1 - γ j.succ.succ + ((j.val : Int) + 2) : Int) : Real) + l) /
        (((γ 1 - c j + ((j.val : Int) + 2) : Int) : Real) + l) := by
  push_cast
  rw [Fin.prod_univ_succ]
  simp only [Fin.succ_zero_eq_one, Fin.val_one, Nat.cast_one]
  rw [← mul_assoc, mul_div_assoc, ← Finset.prod_div_distrib]
  have hhead : ((γ 0 : Real) - (γ 1 + (l : Real))) *
        ((γ 1 : Real) + l - γ 1 + 1) =
      ((γ 0 : Real) - γ 1 - l) * ((l : Real) + 1) := by ring
  rw [hhead]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  push_cast [Fin.val_succ]
  congr 1 <;> ring

private theorem diagonal_smul {V : Type*} [AddCommGroup V] [Module Complex V]
    (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)) (z : Complex) (v : V) :
    (form (z • v) (z • v)).re = Complex.normSq z * (form v v).re := by
  have h : form (z • v) (z • v) = star z * z * form v v := by
    simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      RingHom.id_apply, smul_eq_mul, starRingEnd_apply]
    ring
  rw [h, mul_comm (star z) z]
  change ((z * (starRingEnd Complex) z) * form v v).re = _
  rw [Complex.mul_conj, Complex.re_ofReal_mul]

private theorem moment_product {I : Type*} [Fintype I] (p : Nat)
    (a b : I → Int)
    (m : Nat → Real) (hzero : m 0 = 1)
    (hstep : ∀ l : Nat, l < p → m (l + 1) =
      m l * (((p : Real) - l) * ((l : Real) + 1) *
        ∏ i, ((a i : Real) + l) / ((b i : Real) + l))) :
    let rise := fun (x : Int) (l : Nat) => Polynomial.eval (x : Real) (RisingFactorial Real l)
    ∀ l : Nat, l ≤ p →
      m l = (p.descFactorial l : Real) * (l.factorial : Real) *
        ∏ i, rise (a i) l / rise (b i) l := by
  classical
  intro rise
  have hsucc (x : Int) (l : Nat) : rise x (l + 1) = rise x l * ((x : Real) + l) :=
    ascPochhammer_succ_eval l (x : Real)
  intro l
  induction l with
  | zero => simp [hzero, rise, RisingFactorial]
  | succ l ih =>
      intro hl
      have hlt : l < p := by omega
      rw [hstep l hlt, ih hlt.le, Nat.descFactorial_succ, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le, Nat.cast_succ]
      have hprod : (∏ i, rise (a i) (l + 1) / rise (b i) (l + 1)) =
          (∏ i, rise (a i) l / rise (b i) l) *
          (∏ i, ((a i : Real) + l) / ((b i : Real) + l)) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        rw [hsucc, hsucc, mul_div_mul_comm]
      rw [hprod]
      ring

private theorem rise_pos (x : Int) (hx : 0 < x) (l : Nat) :
    0 < Polynomial.eval (x : Real) (RisingFactorial Real l) := by
  induction l with
  | zero => simp [RisingFactorial]
  | succ l ih =>
    unfold RisingFactorial at *
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (add_pos_of_pos_of_nonneg (by exact_mod_cast hx) l.cast_nonneg)

end RootStringNormMomentsDetail
