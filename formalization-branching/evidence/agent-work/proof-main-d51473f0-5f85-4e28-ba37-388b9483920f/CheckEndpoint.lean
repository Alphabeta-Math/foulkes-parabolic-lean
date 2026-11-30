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

set_option maxHeartbeats 2000000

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

theorem RootStringNormMoments : (∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j))) →
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + (Int.ofNat j.val + 2)
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  ∀ (w : V),
  form w w = 1 →
  w ∈ TauCeti.weightSpace ρ μ →
  (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
  let rise : Int → Nat → Real :=
    fun x ℓ => Polynomial.eval (x : Real) (RisingFactorial Real ℓ)
  let moment : Nat → Real := fun ℓ =>
    Complex.re (form ((F ^ ℓ) w) ((F ^ ℓ) w))
  (∀ ℓ : Nat, Int.ofNat ℓ ≤ p →
    moment ℓ =
      (Nat.descFactorial (Int.toNat p) ℓ : Real) * (Nat.factorial ℓ : Real) *
        Finset.prod Finset.univ (fun j : Fin n => rise (a j) ℓ / rise (b j) ℓ) ∧
    0 < moment ℓ ∧
    ∀ j : Fin n, 0 < rise (a j) ℓ ∧ 0 < rise (b j) ℓ) ∧
  (F ^ (Int.toNat p + 1)) w = 0 ∧
  (∀ r t : Nat, Int.ofNat r + Int.ofNat t ≤ k → (F ^ r) w ≠ 0) ∧
  (∀ B : Int, γ 1 ≤ B → B ≤ γ 0 →
    0 ≤ γ 0 - B ∧
    (∀ i : Fin (n + 1), 0 ≤ B - γ (Fin.succ i) + Int.ofNat i.val) ∧
    (∀ j : Fin n, 0 ≤ B - c j + (Int.ofNat j.val + 1))) ∧
  (∀ j : Fin n,
    2 ≤ Int.ofNat j.val + 2 ∧ Int.ofNat j.val + 2 ≤ b j ∧
      a j = γ 1 - γ (Fin.succ (Fin.succ j)) + (Int.ofNat j.val + 2)) ∧
  H w = (k : Complex) • w ∧
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F) :=
((open RootStringNormMomentsDetail TauCeti in
by
  classical
  intro n γ hγ hγnonneg V _ _ _ ρ hirr hpoly htop form hsym hpos hunit X hadj
    F E H gW W c hc p s S k b a hk μ w hwnorm hwweight hwhigh rise moment
  let _ : ρ.IsIrreducible := hirr
  let hρ := IsPolynomialRep.isRationalRep hpoly
  have hstartup := InitialLeviHighestLine n γ hγ hγnonneg V ρ hirr hpoly htop
    form hsym hpos hunit hadj c hc hk
  obtain ⟨hgW, hW, htail, L, ⟨_, hL, _, hH⟩, _⟩ := hstartup
  have hHw : H w = (k : Complex) • w := hH w ((hL w).mpr ⟨hwweight, hwhigh⟩)
  obtain ⟨v, hv0, hv, hvroot⟩ := htop
  obtain ⟨top, htop0, htopdiag, htoproot⟩ := rotatedTop hρ hv0 hv hvroot
  have hsym' (x y : V) : star (form y x) = form x y := (hsym y x).symm
  -- Xiao (1) and (3) use the same ordered lowerers, cyclic top, and form.
  -- BranchingStepNormRatio incorporates Xiao (2) through the checked adjacent ratio.
  let row : Int → Fin (n + 1) → Int := fun B => Fin.cases B c
  let diagonal : Fin (n + 1) → Module.End Complex V := fun i =>
    X i.succ i.succ - (i.val : Complex) • 1
  let lowering : Fin (n + 1) → Module.End Complex V := fun i =>
    ∑ intermediates ∈ (Finset.Ioi i).powerset,
      let path := Finset.sort intermediates
      let complement := Finset.sort (Finset.Ioi i \ intermediates)
      let rows := List.map Fin.succ path ++ [0]
      let columns := List.map Fin.succ (i :: path)
      (List.zipWith X rows columns).prod *
        (List.map (fun j => diagonal i - diagonal j) complement).prod
  let ξ : Int → V := fun B =>
    (List.ofFn fun i : Fin (n + 1) =>
      lowering i ^ Int.toNat (γ i.castSucc - row B i)).prod top
  let A : Int → Int := fun B =>
    (γ 0 - B) * ∏ i : Fin (n + 1), (B - γ i.succ + (i.succ.val : Int))
  let T : Int → Real := fun B =>
    ∏ j : Fin n, ((B - c j + (j.succ.succ.val : Int) : Int) : Real)
  let N : V → Real := fun x => (form x x).re
  have hraise : ∀ B, γ 1 ≤ B → B ≤ γ 0 →
      ξ B ≠ 0 ∧
      (∀ i : Fin (n + 1), X i.succ i.succ (ξ B) = (row B i : Complex) • ξ B) ∧
      (∀ i j : Fin (n + 1), i < j → X i.succ j.succ (ξ B) = 0) ∧
      (B < γ 0 → F (ξ B) = (A B : Complex) • ξ (B + 1)) :=
    (BranchingRaisingCoefficient n V ρ hpoly hirr γ c hγ hγnonneg hc hk
      form hsym' hpos hunit hadj top htop0 htopdiag htoproot).2.1
  have hlast : F (ξ (γ 0)) = 0 :=
    (BranchingRaisingCoefficient n V ρ hpoly hirr γ c hγ hγnonneg hc hk
      form hsym' hpos hunit hadj top htop0 htopdiag htoproot).2.2.1
  have hratio (B : Int) (hlo : γ 1 ≤ B) (hhi : B < γ 0) :
      N (F (ξ B)) / N (ξ B) = (A B : Real) / T B :=
    (BranchingStepNormRatio n V ρ hpoly hirr γ c hγ hγnonneg hc hk
      form hsym' hpos hunit hadj top htop0 htopdiag htoproot B hlo hhi).2
  have hγ10 : γ 1 ≤ γ 0 := hγ (Fin.zero_le 1)
  have hstart := hraise (γ 1) le_rfl hγ10
  -- The ordered vector and the unit vector are on the same starting line.
  -- Alongside the Levi eigenvalues, the trace action fixes the omitted
  -- coordinate. The resulting full torus weight is needed by the line theorem.
  have hrow : Interlaces γ (row (γ 1)) := by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨hγ10, le_rfl⟩
    | succ j => exact hc j
  have hweight : Fin.cons ((∑ i, γ i) - ∑ i, row (γ 1) i) (row (γ 1)) = μ := by
    have hsum : (∑ i, γ i) - (∑ i, row (γ 1) i) = γ 0 - S := by
      dsimp only [S, s]
      rw [Finset.sum_sub_distrib, Fin.sum_univ_succ γ,
        Fin.sum_univ_succ (fun i : Fin (n + 1) => γ i.succ),
        Fin.sum_univ_succ (row (γ 1))]
      change γ 0 + (γ 1 + ∑ j : Fin n, γ j.succ.succ) - (γ 1 + ∑ j : Fin n, c j) = _
      abel
    rw [hsum]
    rfl
  obtain ⟨u, _, hu⟩ := branchingLeviHighestLineOfInterlaces hρ hγ hv0 hv hvroot _ hrow
  have hξweight := weightFromLeviDiagonals hρ hv0 hv hvroot (row (γ 1)) (ξ (γ 1)) hstart.2.1
  have hξhigh (i j : Fin (n + 2)) (hi : i ≠ 0) (hij : i < j) :
      X i j (ξ (γ 1)) = 0 := by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j => exact hstart.2.2.1 i j (Fin.succ_lt_succ_iff.mp hij)
  have hξmem : ξ (γ 1) ∈ (Complex ∙ u : Submodule Complex V) :=
    (hu _).mpr ⟨hξweight, hξhigh⟩
  have hwmem : w ∈ (Complex ∙ u : Submodule Complex V) :=
    (hu _).mpr ⟨hweight.symm ▸ hwweight, hwhigh⟩
  obtain ⟨zξ, hzξ⟩ := Submodule.mem_span_singleton.mp hξmem
  obtain ⟨zw, hzw⟩ := Submodule.mem_span_singleton.mp hwmem
  have hzξ0 : zξ ≠ 0 := by
    intro hz
    apply hstart.1
    rw [← hzξ, hz, zero_smul]
  have hwscale : w = (zw / zξ) • ξ (γ 1) := by
    rw [← hzξ, smul_smul, div_mul_cancel₀ _ hzξ0, hzw]
  let P := p.toNat
  have hp : 0 ≤ p := sub_nonneg.mpr hγ10
  have hP : (P : Int) = p := Int.toNat_of_nonneg hp
  have hlo (l : Nat) : γ 1 ≤ γ 1 + (l : Int) := by omega
  have hhi (l : Nat) (hl : l ≤ P) : γ 1 + (l : Int) ≤ γ 0 := by
    change (P : Int) = γ 0 - γ 1 at hP
    omega
  have hlt (l : Nat) (hl : l < P) : γ 1 + (l : Int) < γ 0 := by
    change (P : Int) = γ 0 - γ 1 at hP
    omega
  have hpower : ∀ l : Nat, l ≤ P →
      ∃ z : Complex, (F ^ l) w = z • ξ (γ 1 + (l : Int)) := by
    intro l
    induction l with
    | zero => intro _; exact ⟨zw / zξ, by simpa using hwscale⟩
    | succ l ih =>
      intro hl
      have hl' : l < P := by omega
      obtain ⟨z, hz⟩ := ih hl'.le
      refine ⟨z * (A (γ 1 + (l : Int)) : Complex), ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hz, map_smul,
        (hraise _ (hlo l) (hhi l hl'.le)).2.2.2 (hlt l hl'), smul_smul,
        Nat.cast_succ, ← add_assoc]
  -- Cancel only the squared norm of the nonzero ordered vector in (3).
  -- The scale of an arbitrary unit vector is absorbed by sesquilinearity.
  have hstep (l : Nat) (hl : l < P) : moment (l + 1) =
      moment l * (((P : Real) - l) * ((l : Real) + 1) *
        ∏ j, ((a j : Real) + l) / ((b j : Real) + l)) := by
    let B : Int := γ 1 + (l : Int)
    obtain ⟨z, hz⟩ := hpower l hl.le
    have hNB : 0 < N (ξ B) := hpos _ (hraise B (hlo l) (hhi l hl.le)).1
    have hin := (div_eq_iff hNB.ne').mp (hratio B (hlo l) (hlt l hl))
    have hfac : (A B : Real) / T B =
        (((P : Real) - l) * ((l : Real) + 1) *
          ∏ j, ((a j : Real) + l) / ((b j : Real) + l)) := by
      have hreal : (P : Real) = (p : Real) := by exact_mod_cast hP
      rw [hreal]
      have ha_eq (j : Fin n) :
          a j = γ 1 - γ j.succ.succ + ((j.val : Int) + 2) := (htail j).2.2
      have hb_eq (j : Fin n) :
          b j = γ 1 - c j + ((j.val : Int) + 2) := rfl
      simpa only [A, T, B, p, ha_eq, hb_eq] using stepFactor γ c l
    change N ((F ^ (l + 1)) w) = N ((F ^ l) w) * _
    rw [pow_succ', mul_apply_eq_comp, hz, map_smul]
    simp only [N, diagonal_smul]
    change Complex.normSq z * N (F (ξ B)) = Complex.normSq z * N (ξ B) * _
    rw [hin, hfac]
    ring
  -- Xiao (4) follows from the symbolic successor rules and the unit value at zero.
  -- Evaluate the rising-factorial polynomial directly over Real at the integer casts.
  have hmoment0 : moment 0 = 1 := by simp [moment, hwnorm]
  have hformula := moment_product P a b moment hmoment0 hstep
  have hrise (l : Nat) (j : Fin n) : 0 < rise (a j) l ∧ 0 < rise (b j) l := by
    have hb : 0 < b j := lt_of_lt_of_le (by omega) (htail j).2.1
    have hs : 0 ≤ s j := sub_nonneg.mpr (hc j).2
    have ha : 0 < a j := by
      change 0 < b j + s j
      omega
    exact ⟨rise_pos _ ha l, rise_pos _ hb l⟩
  have hmpos (l : Nat) (hl : l ≤ P) : 0 < moment l := by
    rw [hformula l hl]
    exact mul_pos (mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hl)
      (by exact_mod_cast Nat.factorial_pos l)) (Finset.prod_pos fun j _ =>
        div_pos (hrise l j).1 (hrise l j).2)
  have hterminal : (F ^ (P + 1)) w = 0 := by
    obtain ⟨z, hz⟩ := hpower P le_rfl
    have he : γ 1 + (P : Int) = γ 0 := by
      change (P : Int) = γ 0 - γ 1 at hP
      omega
    rw [pow_succ', mul_apply_eq_comp, hz, he, map_smul, hlast, smul_zero]
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hc j).2
  refine ⟨?_, hterminal, ?_, ?_, htail, hHw, hgW, hW⟩
  · intro l hl
    change (l : Int) ≤ p at hl
    have hl' : l ≤ P := by omega
    exact ⟨hformula l hl', hmpos l hl', hrise l⟩
  · intro r t hrt hz
    have hk' : k = p - S := rfl
    change (r : Int) + (t : Int) ≤ k at hrt
    have hr : r ≤ P := by omega
    have hm := hmpos r hr
    have hzero : moment r = 0 := by simp [moment, hz]
    exact (ne_of_gt hm) hzero
  · intro B hB0 hB1
    refine ⟨sub_nonneg.mpr hB1, ?_, ?_⟩
    · intro i
      have hi : (1 : Fin (n + 2)) ≤ i.succ := by
        exact Fin.succ_le_succ_iff.mpr (Fin.zero_le i)
      have hh := hγ hi
      change 0 ≤ B - γ i.succ + (i.val : Int)
      omega
    · intro j
      have hi : (1 : Fin (n + 2)) ≤ (Fin.succ j).castSucc := by
        change 1 ≤ j.val + 1
        omega
      have hh := (hc j).1.trans (hγ hi)
      change 0 ≤ B - c j + ((j.val : Int) + 1)
      omega))

#print axioms RootStringNormMoments
