import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility

set_option maxHeartbeats 2000000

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
  lie_e_f := by simp [u]
  lie_h_e_nsmul := by
    simp [u, sub_lie]
    rw [← Matrix.single_add]
    norm_num
  lie_h_f_nsmul := by
    simp [u, sub_eq_add_neg]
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

-- Xiao (1), empty-tail case. Molev (2.9)–(2.10) leave one root factor each.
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
      rw [show ⁅u 1 1, u 0 1⁆ = -u 0 1 by simp [u], map_neg] at hD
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

-- For Xiao (1), the index-zero lowerer is leftmost in Molev (2.27).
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


section Weight
variable {V : Type*} [AddCommGroup V] [Module Complex V]

private theorem weighted_mul {H P Q : Module.End Complex V} {a b : Complex}
    (hP : H * P - P * H = a • P) (hQ : H * Q - Q * H = b • Q) :
    H * (P * Q) - (P * Q) * H = (a + b) • (P * Q) := by
  calc
    _ = (H * P - P * H) * Q + P * (H * Q - Q * H) := by noncomm_ring
    _ = _ := by rw [hP, hQ, smul_mul_assoc, mul_smul_comm, add_smul]

private theorem weighted_list {ι : Type*} (H : Module.End Complex V)
    (P : ι → Module.End Complex V) (w : ι → Complex)
    (hP : ∀ i, H * P i - P i * H = w i • P i) (l : List ι) :
    H * (l.map P).prod - (l.map P).prod * H = (l.map w).sum • (l.map P).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simpa only [List.map_cons, List.prod_cons, List.sum_cons] using weighted_mul (hP i) ih

private theorem weighted_pow {H P : Module.End Complex V} {a : Complex}
    (hP : H * P - P * H = a • P) (q : Nat) :
    H * P ^ q - P ^ q * H = ((q : Complex) * a) • P ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using weighted_mul ih hP

private theorem weighted_apply {H P : Module.End Complex V} {a b : Complex} {v : V}
    (hP : H * P - P * H = a • P) (hv : H v = b • v) :
    H (P v) = (a + b) • P v := by
  have hc := congrArg (fun T : Module.End Complex V => T v) hP
  change H (P v) - P (H v) = a • P v at hc
  rw [sub_eq_iff_eq_add, hv, map_smul, ← add_smul] at hc
  exact hc

variable {r : Type*} [Fintype r] [DecidableEq r]
variable (D : Matrix r r Complex →ₗ⁅Complex⁆ Module.End Complex V)

private abbrev root (i j : r) : Module.End Complex V := D (Matrix.single i j 1)

private def delta (a i : r) : Complex := if a = i then 1 else 0

private theorem diagonal_root (a i j : r) :
    root D a a * root D i j - root D i j * root D a a =
      (delta a i - delta a j) • root D i j := by
  have h := D.map_lie (Matrix.single a a 1) (Matrix.single i j 1)
  change D _ = root D a a * root D i j - root D i j * root D a a at h
  rw [← h, unit_bracket]
  by_cases hi : a = i
  · subst i
    by_cases hj : a = j
    · subst j
      simp [delta, root]
    · simp [delta, root, hj, Ne.symm hj]
  · by_cases hj : a = j
    · subst j
      simp [delta, root, hi]
    · simp [delta, root, hi, hj, Ne.symm hj]

private theorem diagonal_chain (a i z : r) (path : List r) :
    let factors := (path ++ [z]).zipWith (root D) (i :: path)
    root D a a * factors.prod - factors.prod * root D a a =
      (delta a z - delta a i) • factors.prod := by
  induction path generalizing i with
  | nil =>
    simpa using diagonal_root D a z i
  | cons j path ih =>
    simp only [List.cons_append, List.zipWith_cons_cons, List.prod_cons]
    dsimp only at ih
    have h := weighted_mul (diagonal_root D a j i) (ih j)
    rw [show delta a j - delta a i + (delta a z - delta a j) =
      delta a z - delta a i by ring] at h
    exact h

private theorem diagonal_shift (a i : r) (t : Complex) :
    Commute (root D a a) (root D i i - t • 1) := by
  change _ * _ = _ * _
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  congr 1
  exact sub_eq_zero.mp (by simpa using diagonal_root D a i i)

-- Xiao (1), using Molev (2.10) and Lemma 2.5. The path bracket telescopes
-- before the powerset is summed. This keeps the exact ordered lowering word.
theorem lowering_weight {n : Nat}
    (D : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex →ₗ⁅Complex⁆ Module.End Complex V)
    (a : Fin (n + 2)) (i : Fin (n + 1)) :
    let X := root D
    let shiftedDiagonal : Fin (n + 1) → Module.End Complex V := fun i =>
      X i.succ i.succ - (i.val : Complex) • 1
    let lowering : Module.End Complex V :=
      ∑ intermediates ∈ (Finset.Ioi i).powerset,
        let path := intermediates.sort
        let complement := (Finset.Ioi i \ intermediates).sort
        let rows := path.map Fin.succ ++ [0]
        let columns := (i :: path).map Fin.succ
        (rows.zipWith X columns).prod *
          (complement.map (fun j => shiftedDiagonal i - shiftedDiagonal j)).prod
    X a a * lowering - lowering * X a a =
      (delta a 0 - delta a i.succ) • lowering := by
  dsimp only
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro intermediates _
  let path := intermediates.sort
  let complement := (Finset.Ioi i \ intermediates).sort
  let shift : Fin (n + 1) → Module.End Complex V := fun j =>
    root D j.succ j.succ - (j.val : Complex) • 1
  have hp := diagonal_chain D a i.succ 0 (path.map Fin.succ)
  have hc : ∀ j, root D a a * (shift i - shift j) - (shift i - shift j) * root D a a =
      (0 : Complex) • (shift i - shift j) := by
    intro j
    rw [zero_smul, sub_eq_zero]
    exact (diagonal_shift D a i.succ i.val).sub_right (diagonal_shift D a j.succ j.val)
  have hprod := weighted_list (root D a a) (fun j => shift i - shift j)
      (fun _ => 0) hc complement
  have hzero : (complement.map (fun _ => (0 : Complex))).sum = 0 := by simp
  rw [hzero] at hprod
  simpa only [add_zero, List.map_cons] using weighted_mul hp hprod

-- Xiao (1). Once each summand has the same weight, the exponent at the
-- selected index is the only exponent that changes its Levi eigenvalue.
theorem ordered_lowering_weight {n : Nat}
    (D : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex →ₗ⁅Complex⁆ Module.End Complex V)
    (a : Fin (n + 1)) (q : Fin (n + 1) → Nat) (v : V) (t : Complex)
    (hv : root D a.succ a.succ v = t • v) :
    let X := root D
    let shift : Fin (n + 1) → Module.End Complex V := fun i =>
      X i.succ i.succ - (i.val : Complex) • 1
    let lowering : Fin (n + 1) → Module.End Complex V := fun i =>
      ∑ intermediates ∈ (Finset.Ioi i).powerset,
        let path := intermediates.sort
        let complement := (Finset.Ioi i \ intermediates).sort
        let rows := path.map Fin.succ ++ [0]
        let columns := (i :: path).map Fin.succ
        (rows.zipWith X columns).prod *
          (complement.map (fun j => shift i - shift j)).prod
    let w := (List.ofFn fun i => lowering i ^ q i).prod v
    X a.succ a.succ w = (t - (q a : Complex)) • w := by
  intro X shift lowering w
  let weight : Fin (n + 1) → Complex :=
    fun i => if a = i then -(q i : Complex) else 0
  have hpow (i : Fin (n + 1)) :
      X a.succ a.succ * lowering i ^ q i - lowering i ^ q i * X a.succ a.succ =
        weight i • lowering i ^ q i := by
    have h := weighted_pow (lowering_weight D a.succ i) (q i)
    change X a.succ a.succ * lowering i ^ q i - lowering i ^ q i * X a.succ a.succ =
      ((q i : Complex) * (delta a.succ 0 - delta a.succ i.succ)) • lowering i ^ q i at h
    rwa [show (q i : Complex) * (delta a.succ 0 - delta a.succ i.succ) = weight i by
      by_cases hai : a = i <;>
        simp [delta, weight, Fin.succ_ne_zero, hai]] at h
  have hsum : ((List.finRange (n + 1)).map weight).sum = -(q a : Complex) := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    simp [weight]
  have h := weighted_list (X a.succ a.succ) (fun i => lowering i ^ q i)
    weight hpow (List.finRange (n + 1))
  rw [hsum, ← List.ofFn_eq_map] at h
  simpa only [w, sub_eq_neg_add] using weighted_apply h hv

-- Use the interlacing upper bounds before converting any exponent to Nat.
theorem interlacing_lowering_diagonal {n : Nat}
    (D : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex →ₗ⁅Complex⁆ Module.End Complex V)
    (a : Fin (n + 1)) (γ : Fin (n + 2) → Int) (μ : Fin (n + 1) → Int)
    (hμ : ∀ i, μ i ≤ γ i.castSucc) (top : V)
    (htop : root D a.succ a.succ top = (γ a.castSucc : Complex) • top) :
    let X := root D
    let shift : Fin (n + 1) → Module.End Complex V := fun i =>
      X i.succ i.succ - (i.val : Complex) • 1
    let lowering : Fin (n + 1) → Module.End Complex V := fun i =>
      ∑ intermediates ∈ (Finset.Ioi i).powerset,
        let path := intermediates.sort
        let complement := (Finset.Ioi i \ intermediates).sort
        let rows := path.map Fin.succ ++ [0]
        let columns := (i :: path).map Fin.succ
        (rows.zipWith X columns).prod *
          (complement.map (fun j => shift i - shift j)).prod
    let w := (List.ofFn fun i => lowering i ^ (γ i.castSucc - μ i).toNat).prod top
    X a.succ a.succ w = (μ a : Complex) • w := by
  intro X shift lowering w
  have hexponent : (↑(γ a.castSucc - μ a).toNat : Int) = γ a.castSucc - μ a :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hμ a))
  have hcast : ((γ a.castSucc - μ a).toNat : Complex) =
      (γ a.castSucc : Complex) - (μ a : Complex) := by exact_mod_cast hexponent
  have h := ordered_lowering_weight D a (fun i => (γ i.castSucc - μ i).toNat)
    top (γ a.castSucc : Complex) htop
  simpa only [hcast, sub_sub_cancel] using h

private theorem root_bracket (a b i j : r) :
    root D a b * root D i j - root D i j * root D a b =
      (if b = i then root D a j else 0) - (if j = a then root D i b else 0) := by
  have h := D.map_lie (Matrix.single a b 1) (Matrix.single i j 1)
  change D _ = root D a b * root D i j - root D i j * root D a b at h
  rw [← h, unit_bracket, map_sub]
  split <;> split <;> simp_all [root]

private theorem list_eigenvector {ι : Type*} (P : ι → Module.End Complex V)
    (w : ι → Complex) (v : V) (l : List ι) (h : ∀ j ∈ l, P j v = w j • v) :
    (l.map P).prod v = (l.map w).prod • v := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hj := h j (by simp)
    have ht := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ht, map_smul, hj, smul_smul]
    rw [mul_comm]

variable {n : Nat}
variable (Dₙ : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex →ₗ⁅Complex⁆ Module.End Complex V)

private theorem succ_ne_one {i : Fin (n + 1)} (h : i ≠ 0) :
    i.succ ≠ (1 : Fin (n + 2)) := fun he => h (Fin.succ_inj.mp he)

private theorem first_raise_chain (i : Fin (n + 1)) (hi : i ≠ 0)
    (path : List (Fin (n + 1))) (hpath : ∀ j ∈ path, j ≠ 0)
    (v : V) (hv : ∀ j : Fin (n + 1), j ≠ 0 → root Dₙ 1 j.succ v = 0) :
    let P := ((path.map Fin.succ ++ [0]).zipWith (root Dₙ)
      ((i :: path).map Fin.succ)).prod
    root Dₙ 1 0 (P v) = P (root Dₙ 1 0 v) := by
  induction path generalizing i with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.map_cons, List.zipWith_cons_cons,
      List.zipWith_nil_left, List.prod_cons, List.prod_nil, mul_one]
    have h := root_bracket Dₙ 1 0 0 i.succ
    rw [ite_eq_left rfl, ite_eq_right (succ_ne_one hi), sub_zero] at h
    have hh := congrArg (fun T : Module.End Complex V => T v) h
    change root Dₙ 1 0 (root Dₙ 0 i.succ v) -
      root Dₙ 0 i.succ (root Dₙ 1 0 v) = root Dₙ 1 i.succ v at hh
    rw [hv _ hi] at hh
    exact sub_eq_zero.mp hh
  | cons j path ih =>
    have hj := hpath j (by simp)
    have htail := ih j hj (fun k hk => hpath k (List.mem_cons_of_mem _ hk))
    have h := root_bracket Dₙ 1 0 j.succ i.succ
    rw [ite_eq_right (Fin.succ_ne_zero j).symm, ite_eq_right (succ_ne_one hi), sub_zero] at h
    have hc := sub_eq_zero.mp h
    simp only [List.map_cons, List.cons_append, List.zipWith_cons_cons,
      List.prod_cons, mul_apply_eq_comp] at htail ⊢
    rw [← mul_apply_eq_comp, hc, mul_apply_eq_comp, htail]

-- For the upper endpoint in Xiao (1), only the first raiser is needed.
-- The mixed relation of Molev (2.19) follows here by commuting through
-- the Levi edges, then using highestness on the sole last-row edge.
theorem first_raise_lowering_tail (i : Fin (n + 1)) (hi : i ≠ 0)
    (v : V) (μ : Fin (n + 1) → Complex)
    (hdiag : ∀ j : Fin (n + 1), root Dₙ j.succ j.succ v = μ j • v)
    (hpos : ∀ j : Fin (n + 1), j ≠ 0 → root Dₙ 1 j.succ v = 0) :
    let X := root Dₙ
    let shift : Fin (n + 1) → Module.End Complex V := fun j =>
      X j.succ j.succ - (j.val : Complex) • 1
    let lowering : Module.End Complex V :=
      ∑ intermediates ∈ (Finset.Ioi i).powerset,
        let path := intermediates.sort
        let complement := (Finset.Ioi i \ intermediates).sort
        (List.zipWith X (path.map Fin.succ ++ [0]) ((i :: path).map Fin.succ)).prod *
          (complement.map (fun j => shift i - shift j)).prod
    X 1 0 (lowering v) = lowering (X 1 0 v) := by
  dsimp only
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro intermediates hinter
  let path := intermediates.sort
  let complement := (Finset.Ioi i \ intermediates).sort
  let shift : Fin (n + 1) → Module.End Complex V := fun j =>
    root Dₙ j.succ j.succ - (j.val : Complex) • 1
  let c : Fin (n + 1) → Complex := fun j => μ j - (j.val : Complex)
  let P := ((path.map Fin.succ ++ [0]).zipWith (root Dₙ) ((i :: path).map Fin.succ)).prod
  let Q := (complement.map (fun j => shift i - shift j)).prod
  let F := root Dₙ 1 0
  change F ((P * Q) v) = (P * Q) (F v)
  have hz {j : Fin (n + 1)} (hj : j ∈ Finset.Ioi i) : j ≠ 0 :=
    ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) (Finset.mem_Ioi.mp hj))
  have hp : ∀ j ∈ path, j ≠ 0 := by
    intro j hj
    exact hz (Finset.mem_powerset.mp hinter (by simpa [path] using hj))
  have hc (j : Fin (n + 1)) :
      shift j v = c j • v := by
    change (root Dₙ j.succ j.succ v - (j.val : Complex) • v) = _
    rw [hdiag, ← sub_smul]
  have hF (j : Fin (n + 1)) (hj : j ≠ 0) : Commute (shift j) F := by
    have h := root_bracket Dₙ j.succ j.succ 1 0
    rw [ite_eq_right (succ_ne_one hj), ite_eq_right (Fin.succ_ne_zero j).symm, sub_zero] at h
    change (root Dₙ j.succ j.succ - (j.val : Complex) • 1) * F =
      F * (root Dₙ j.succ j.succ - (j.val : Complex) • 1)
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [show root Dₙ j.succ j.succ * F = F * root Dₙ j.succ j.succ from sub_eq_zero.mp h]
  have hd (j : Fin (n + 1)) (hj : j ≠ 0) :
      shift j (F v) = c j • F v := by
    have h := congrArg (fun T : Module.End Complex V => T v) (hF j hj).eq
    change shift j (F v) = F (shift j v) at h
    rw [hc, map_smul] at h
    exact h
  have hQ : Q v = (complement.map (fun j => c i - c j)).prod • v := by
    apply list_eigenvector
    intro j _
    simp only [LinearMap.sub_apply, hc, sub_smul]
  have hQF : Q (F v) = (complement.map (fun j => c i - c j)).prod • F v := by
    apply list_eigenvector
    intro j hj
    have hjmem : j ∈ Finset.Ioi i \ intermediates := by simpa [complement] using hj
    have hj' := hz (Finset.mem_sdiff.mp hjmem).1
    calc
      (shift i - shift j) (F v) = shift i (F v) - shift j (F v) := rfl
      _ = c i • F v - c j • F v := by rw [hd i hi, hd j hj']
      _ = (c i - c j) • F v := (sub_smul (c i) (c j) (F v)).symm
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hQ, hQF, map_smul, map_smul, map_smul]
  rw [first_raise_chain Dₙ i hi path hp v hpos]

end Weight

-- The one-step reversible range is exactly the interlacing interval.
theorem raising_scalar_ne_zero {n : Nat} (γ : Fin (n + 2) → Int)
    (hγ : Antitone γ) (i : Fin (n + 1)) (t : Int)
    (hlo : γ i.succ ≤ t) (hhi : t < γ i.castSucc) :
    -(∏ j : Fin (n + 2), (t - (i.val : Int) - (γ j - (j.val : Int)))) ≠ 0 := by
  apply neg_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  by_cases hj : j ≤ i.castSucc
  · have hv : j.val ≤ i.val := hj
    have hg := hγ hj
    omega
  · have hj' : i.succ ≤ j := by
      change i.val + 1 ≤ j.val
      have ht : ¬j.val ≤ i.val := hj
      omega
    have hv : i.val + 1 ≤ j.val := hj'
    have hg := hγ hj'
    omega

-- Molev (2.28) with first index zero is exactly Xiao (1).
theorem first_raising_scalar {n : Nat} (γ : Fin (n + 2) → Int) (B : Int) :
    -(∏ j : Fin (n + 2), (B - (γ j - (j.val : Int)))) =
      (γ 0 - B) * ∏ j : Fin (n + 1), (B - γ j.succ + (j.succ.val : Int)) := by
  rw [Fin.prod_univ_succ, ← neg_mul]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro j _
    ring

end BranchingRaisingChecks
#print axioms BranchingRaisingChecks.ordered_lowering_weight
#print axioms BranchingRaisingChecks.raising_scalar_ne_zero
#print axioms BranchingRaisingChecks.first_raising_scalar
#print axioms BranchingRaisingChecks.interlacing_lowering_diagonal

#print axioms BranchingRaisingChecks.firstLoweringStep
#print axioms BranchingRaisingChecks.reviewedRankTwo
#print axioms BranchingRaisingChecks.positiveLeviRootCommutes
#print axioms BranchingRaisingChecks.lowerBound
#print axioms BranchingRaisingChecks.first_raise_lowering_tail
