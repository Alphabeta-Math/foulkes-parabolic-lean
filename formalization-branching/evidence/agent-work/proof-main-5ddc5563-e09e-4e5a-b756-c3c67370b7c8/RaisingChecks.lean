import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

namespace BranchingRaisingChecks
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem unit_bracket {r : Type*} [Fintype r] [DecidableEq r]
    (a b i j : r) :
    ⁅Matrix.single a b (1 : Complex), Matrix.single i j (1 : Complex)⁆ =
      (if b = i then Matrix.single a j 1 else 0) -
        (if j = a then Matrix.single i b 1 else 0) := by
  change Matrix.single a b 1 * Matrix.single i j 1 -
    Matrix.single i j 1 * Matrix.single a b 1 = _
  congr 1
  · by_cases h : b = i
    · subst i
      simp [Matrix.single_mul_single_same]
    · simp [h, Matrix.single_mul_single_of_ne _ _ _ _ h]
  · by_cases h : j = a
    · subst j
      simp [Matrix.single_mul_single_same]
    · simp [h, Matrix.single_mul_single_of_ne _ _ _ _ h]

-- Xiao, equation (1), final assertion. Both products of the underlying units vanish.
theorem positiveLeviRootCommutes {n : Nat} {V : Type*} [AddCommGroup V]
    [Module Complex V] (D : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex →ₗ⁅Complex⁆
      Module.End Complex V) (i j : Fin (n + 1)) (hij : i < j) :
    Commute (D (Matrix.single i.succ j.succ 1)) (D (Matrix.single 1 0 1)) := by
  have hj : j.succ ≠ (1 : Fin (n + 2)) := by
    intro h
    have hv := congrArg Fin.val h
    change j.val + 1 = 1 at hv
    change i.val < j.val at hij
    omega
  have h := D.map_lie (Matrix.single i.succ j.succ 1) (Matrix.single 1 0 1)
  rw [unit_bracket, ite_eq_right hj, ite_eq_right (Fin.succ_ne_zero i).symm, sub_self, map_zero] at h
  exact (sub_eq_zero.mp h.symm : _)

theorem lowerBound {n : Nat} (γ : Fin (n + 2) → Int) (c : Fin n → Int)
    (hγ : Antitone γ)
    (hc : ∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j) (j : Fin n) :
    Int.ofNat (Fin.val j.succ.succ) ≤
      γ 1 - c j + Int.ofNat (Fin.val j.succ.succ) := by
  have hidx : (1 : Fin (n + 2)) ≤ j.succ.castSucc := by
    change 1 ≤ j.val + 1
    omega
  have h := (hc j).trans (hγ hidx)
  omega

private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) Complex

private abbrev u (i j : Fin 2) : Mat₂ := Matrix.single i j 1

private theorem rotatedTriple : IsSl2Triple (u 1 1 - u 0 0) (u 1 0) (u 0 1) where
  h_ne_zero := by
    intro h
    have he := congrArg (fun M : Mat₂ => M 1 1) h
    simp [u] at he
  lie_e_f := by simp [u, unit_bracket]
  lie_h_e_nsmul := by
    simp [u, sub_lie, unit_bracket]
    rw [← Matrix.single_add]
    norm_num
  lie_h_f_nsmul := by
    simp [u, unit_bracket, sub_eq_add_neg]
    rw [← neg_add, ← Matrix.single_add]
    norm_num

private theorem diagonal_power {V : Type*} [AddCommGroup V] [Module Complex V]
    (D L : Module.End Complex V) (v : V) (weight : Complex)
    (hD : D v = weight • v) (hDL : D * L - L * D = -L) (q : Nat) :
    D ((L ^ q) v) = (weight - (q : Complex)) • (L ^ q) v := by
  induction q with
  | zero => simpa using hD
  | succ q ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hc := congrArg (fun T : Module.End Complex V => T ((L ^ q) v)) hDL
    change D (L ((L ^ q) v)) - L (D ((L ^ q) v)) = - L ((L ^ q) v) at hc
    rw [sub_eq_iff_eq_add, ih, map_smul, ← neg_one_smul Complex, ← add_smul] at hc
    rw [hc]
    push_cast
    congr 1
    ring

-- Xiao (1), empty-tail case. Molev (2.9) leaves the single root factor.
-- The matrix-unit sl₂ string gives his coefficient (2.28) directly in this rank.
theorem rankTwoString {V : Type*} [AddCommGroup V] [Module Complex V]
    (D : Mat₂ →ₗ⁅Complex⁆ Module.End Complex V)
    (γ₀ γ₁ : Int) (hγ : γ₁ ≤ γ₀) (v : V) (hv : v ≠ 0)
    (hd₁ : D (u 1 1) v = (γ₀ : Complex) • v)
    (hd₀ : D (u 0 0) v = (γ₁ : Complex) • v)
    (he : D (u 1 0) v = 0) :
    let ξ : Int → V := fun B => (D (u 0 1) ^ (γ₀ - B).toNat) v
    (∀ B : Int, γ₁ ≤ B → B ≤ γ₀ →
      ξ B ≠ 0 ∧ D (u 1 1) (ξ B) = (B : Complex) • ξ B ∧
      (B < γ₀ → D (u 1 0) (ξ B) =
        (↑((γ₀ - B) * (B - γ₁ + 1)) : Complex) • ξ (B + 1))) ∧
      D (u 1 0) (ξ γ₀) = 0 := by
  let :=  LieRingModule.compLieHom V D
  let :=  LieModule.compLieHom V D
  have hp : rotatedTriple.HasPrimitiveVectorWith v ((γ₀ : Complex) - γ₁) := by
    refine ⟨hv, ?_, he⟩
    change D (u 1 1 - u 0 0) v = _
    rw [map_sub, LinearMap.sub_apply, hd₁, hd₀, sub_smul]
  dsimp only
  constructor
  · intro B hB₁ hB₀
    have hnb : (↑(γ₀ - B).toNat : Int) = γ₀ - B := Int.toNat_of_nonneg (by omega)
    have hnp : (↑(γ₀ - γ₁).toNat : Int) = γ₀ - γ₁ := Int.toNat_of_nonneg (by omega)
    have hnpC : (γ₀ : Complex) - γ₁ = ((γ₀ - γ₁).toNat : Nat) := by
      exact_mod_cast hnp.symm
    have hnbC : ((γ₀ - B).toNat : Complex) = (γ₀ : Complex) - B := by
      exact_mod_cast hnb
    refine ⟨hp.pow_toEnd_f_ne_zero_of_eq_nat hnpC (by omega), ?_, ?_⟩
    · have hD := D.map_lie (u 1 1) (u 0 1)
      rw [show ⁅u 1 1, u 0 1⁆ = -u 0 1 by simp [u, unit_bracket], map_neg] at hD
      have hh := diagonal_power _ _ _ _ hd₁ hD.symm (γ₀ - B).toNat
      rw [hnbC] at hh
      convert hh using 2
      ring
    · intro hBt
      let q := (γ₀ - (B + 1)).toNat
      have hq : (↑q : Int) = γ₀ - (B + 1) := Int.toNat_of_nonneg (by omega)
      have hqC : (q : Complex) = (γ₀ : Complex) - ((B : Complex) + 1) := by
        exact_mod_cast hq
      have hsucc : (γ₀ - B).toNat = q + 1 := by omega
      rw [hsucc]
      have hh := hp.lie_e_pow_succ_toEnd_f q
      change D (u 1 0) ((D (u 0 1) ^ (q + 1)) v) =
        ((↑q + 1) * ((γ₀ : Complex) - γ₁ - ↑q)) • (D (u 0 1) ^ q) v at hh
      rw [hqC] at hh
      convert hh using 2
      push_cast
      ring
  · simpa using he

-- For Xiao (1), the index-zero lowerer is leftmost in Molev (2.10).
-- Splitting the list exposes the first factor directly.
theorem firstLoweringStep {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (γ : Fin (n + 2) → Int) (c : Fin n → Int)
    (lowering : Fin (n + 1) → Module.End Complex V) (top : V) (B : Int)
    (hB : B < γ 0) :
    let μ : Int → Fin (n + 1) → Int := fun b => Fin.cases b c
    let ξ : Int → V := fun b =>
      (List.prod (List.ofFn fun i : Fin (n + 1) =>
        lowering i ^ (γ i.castSucc - μ b i).toNat)) top
    lowering 0 (ξ (B + 1)) = ξ B := by
  dsimp only
  have hsteps : (γ 0 - B).toNat = (γ 0 - (B + 1)).toNat + 1 := by omega
  simp only [List.ofFn_succ, List.prod_cons, Fin.cases_zero, Fin.cases_succ]
  change lowering 0 (((lowering 0 ^ (γ 0 - (B + 1)).toNat) * _) top) =
    ((lowering 0 ^ (γ 0 - B).toNat) * _) top
  rw [hsteps, pow_succ', mul_assoc]
  simp only [mul_apply_eq_comp]

theorem reviewedRankTwo :
let n : Nat := 0
∀ (V : Type*) [AddCommGroup V] [Module Complex V]
  (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
  (hPolynomial : TauCeti.IsPolynomialRep ρ),
  Representation.IsIrreducible ρ →
  ∀ (γ : Fin (n + 2) → Int) (c : Fin n → Int),
    Antitone γ →
    (∀ i, 0 ≤ γ i) →
    (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
      c j ≥ γ (Fin.succ (Fin.succ j))) →
    let p : Int := γ 0 - γ 1
    let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
    let S : Int := Finset.sum Finset.univ s
    let k : Int := p - S
    let b : Fin n → Int := fun j =>
      γ 1 - c j + Int.ofNat (Fin.val (Fin.succ (Fin.succ j)))
    let _a : Fin n → Int := fun j => b j + s j
    0 ≤ k →
    let X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V := fun i j =>
      TauCeti.IsRationalRep.differential
        (TauCeti.IsPolynomialRep.isRationalRep hPolynomial) (Matrix.single i j 1)
    let F := X 1 0
    let _E := X 0 1
    let _H := X 0 0 - X 1 1
    let _W := ρ (TauCeti.transvectionWeylElement (A := Complex)
      (show (1 : Fin (n + 2)) ≠ 0 from Fin.succ_ne_zero (0 : Fin (n + 1))))
    ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
      (∀ x y : V, star (form y x) = form x y) →
      (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
      (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
        form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
      (∀ (i j : Fin (n + 2)) (x y : V), form (X i j x) y = form x (X j i y)) →
      let axis : Fin (n + 2) → Fin (n + 2) := Fin.lastCases 0 Fin.succ
      ∀ (top : V), top ≠ 0 →
        (∀ i : Fin (n + 2), X (axis i) (axis i) top = (γ i : Complex) • top) →
        (∀ i j : Fin (n + 2), i < j → X (axis i) (axis j) top = 0) →
        let μ : Int → Fin (n + 1) → Int := fun B => Fin.cases B c
        let shiftedDiagonal : Fin (n + 1) → Module.End Complex V := fun i =>
          X (Fin.succ i) (Fin.succ i) - (Fin.val i : Complex) • 1
        let lowering : Fin (n + 1) → Module.End Complex V := fun i =>
          Finset.sum (Finset.powerset (Finset.Ioi i)) fun intermediates =>
            let path := Finset.sort intermediates
            let complement := Finset.sort (Finset.Ioi i \ intermediates)
            let rows := List.map Fin.succ path ++ [0]
            let columns := List.map Fin.succ (i :: path)
            List.prod (List.zipWith X rows columns) *
              List.prod (List.map (fun j => shiftedDiagonal i - shiftedDiagonal j) complement)
        let ξ : Int → V := fun B =>
          (List.prod (List.ofFn fun i : Fin (n + 1) =>
            lowering i ^ Int.toNat (γ (Fin.castSucc i) - μ B i))) top
        let A : Int → Int := fun B => (γ 0 - B) *
          Finset.prod (Finset.univ : Finset (Fin (n + 1))) (fun i =>
            B - γ (Fin.succ i) + Int.ofNat (Fin.val (Fin.succ i)))
        (∀ j : Fin n, Int.ofNat (Fin.val (Fin.succ (Fin.succ j))) ≤ b j) ∧
        (∀ B : Int, γ 1 ≤ B → B ≤ γ 0 →
          ξ B ≠ 0 ∧
          (∀ i : Fin (n + 1), X (Fin.succ i) (Fin.succ i) (ξ B) = (μ B i : Complex) • ξ B) ∧
          (∀ i j : Fin (n + 1), i < j → X (Fin.succ i) (Fin.succ j) (ξ B) = 0) ∧
          (B < γ 0 → F (ξ B) = (A B : Complex) • ξ (B + 1))) ∧
        F (ξ (γ 0)) = 0 ∧
        (∀ i j : Fin (n + 1), i < j → Commute (X (Fin.succ i) (Fin.succ j)) F) := by
  intro n V _ _ ρ hPolynomial _ γ c hγ _ hc p s S k b a hk X F E H W form _ _ _ _
    axis top htop hdiag hpos μ shiftedDiagonal lowering ξ A
  have hγ₁ : γ 1 ≤ γ 0 := hγ (by decide)
  let D := TauCeti.IsRationalRep.differential (TauCeti.IsPolynomialRep.isRationalRep hPolynomial)
  have hd₁ : D (u 1 1) top = (γ 0 : Complex) • top := hdiag 0
  have hd₀ : D (u 0 0) top = (γ 1 : Complex) • top := hdiag 1
  have he : D (u 1 0) top = 0 := hpos 0 1 (by decide)
  have hlower : lowering 0 = D (u 0 1) := by
    have hempty : Finset.Ioi (0 : Fin 1) = ∅ := by
      ext i
      rw [Fin.eq_zero i]
      simp
    simp [lowering, hempty, X, D, u]
  have hξ (B : Int) : ξ B = (D (u 0 1) ^ (γ 0 - B).toNat) top := by
    change (List.ofFn (fun i : Fin 1 =>
      lowering i ^ (γ i.castSucc - μ B i).toNat)).prod top = _
    rw [List.ofFn_succ]
    simp [μ, hlower]
  have hA (B : Int) : A B = (γ 0 - B) * (B - γ 1 + 1) := by
    simp [A, Fin.prod_univ_succ]
  obtain ⟨hs, htopString⟩ := rankTwoString D (γ 0) (γ 1) hγ₁ top htop hd₁ hd₀ he
  refine ⟨fun j => j.elim0, ?_, ?_, ?_⟩
  · intro B hB₁ hB₀
    obtain ⟨hn, hdiagB, hraiseB⟩ := hs B hB₁ hB₀
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hξ B).symm ▸ hn
    · intro i
      rw [Fin.eq_zero i, hξ]
      exact hdiagB
    · intro i j hij
      rw [Fin.eq_zero i, Fin.eq_zero j] at hij
      exact (lt_irrefl 0 hij).elim
    · intro hB
      rw [hξ, hξ, hA]
      exact hraiseB hB
  · rw [hξ]
    exact htopString
  · intro i j hij
    exact positiveLeviRootCommutes D i j hij

#print axioms firstLoweringStep
#print axioms reviewedRankTwo
#print axioms positiveLeviRootCommutes
#print axioms lowerBound
#print axioms rankTwoString
end BranchingRaisingChecks
