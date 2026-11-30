import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import FoulkesBranching.RootStringNormMoments

set_option maxHeartbeats 2000000

namespace BranchingMomentDerivativeDetail

open scoped BigOperators

private noncomputable def rising (x l : Nat) : Complex :=
  (x.ascFactorial l : Complex)

-- Xiao (4) gives real moments in the registered supplier. At a nonnegative
-- integer base, its rising polynomial evaluates to the natural rising factorial.
private theorem eval_rising (x : Int) (hx : 0 ≤ x) (l : Nat) :
    Polynomial.eval (x : Real) (RisingFactorial Real l) = (x.toNat.ascFactorial l : Real) := by
  unfold RisingFactorial
  rw [← ascPochhammer_nat_eq_natCast_ascFactorial Real]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg hx).symm

private theorem moment_coefficient {ι : Type*} [Fintype ι] (a b : ι → Int)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (P l : Nat) (v : Real)
    (hv : v = (P.descFactorial l : Real) * (l.factorial : Real) *
      ∏ j, Polynomial.eval (a j : Real) (RisingFactorial Real l) /
        Polynomial.eval (b j : Real) (RisingFactorial Real l)) :
    Complex.ofReal v / (l.factorial : Complex) ^ 2 =
      (P.choose l : Complex) * ∏ j, rising (a j).toNat l / rising (b j).toNat l := by
  have hfac : (l.factorial : Complex) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  rw [hv]
  simp_rw [eval_rising _ (ha _) _, eval_rising _ (hb _) _]
  push_cast
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  unfold rising
  field_simp

private theorem split_rising_prod {ι : Type*} [Fintype ι] (a b : ι → Nat)
    (K l : Nat) :
    (∏ j, rising (a j) (K + l) / rising (b j) (K + l)) =
      (∏ j, rising (a j) K / rising (b j) K) *
        (∏ j, rising (a j + K) l / rising (b j + K) l) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have split (x : Nat) :
      rising x (K + l) = rising x K * rising (x + K) l := by
    unfold rising
    exact_mod_cast (Nat.ascFactorial_mul_ascFactorial x K l).symm
  rw [split (a j), split (b j), div_mul_div_comm]

-- In Xiao (5), differentiation acts on each monomial. Split the finite range
-- at K, discard the terms of degree < K, and write the surviving index as K+l.
private theorem derivative_sum (P K T : Nat) (hP : P = K + T) (coeff : Nat → Complex) :
    Polynomial.eval (-1) (Nat.iterate Polynomial.derivative K
      (∑ i ∈ Finset.range (P + 1), Polynomial.C (coeff i) * Polynomial.X ^ i)) =
      ∑ l ∈ Finset.range (T + 1),
        coeff (K + l) * ((K + l).descFactorial K : Complex) * (-1 : Complex) ^ l := by
  rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [show P + 1 = K + (T + 1) by omega, Finset.sum_range_add]
  have hzero : (∑ i ∈ Finset.range K,
      coeff i * ((i.descFactorial K : Complex) * (-1 : Complex) ^ (i - K))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul, mul_zero]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro l _
  rw [show K + l - K = l by omega, mul_assoc]

private theorem choose_derivative (P K T l : Nat) (hP : P = K + T) :
    (P.choose (K + l) : Complex) * ((K + l).descFactorial K : Complex) =
      (P.descFactorial K : Complex) * (T.choose l : Complex) := by
  have h := Nat.choose_mul (n := P) (k := K + l) (s := K) (Nat.le_add_right K l)
  rw [Nat.add_sub_cancel_left, show P - K = T by omega] at h
  rw [Nat.descFactorial_eq_factorial_mul_choose (K + l) K,
    Nat.descFactorial_eq_factorial_mul_choose P K]
  push_cast
  exact_mod_cast (calc
    P.choose (K + l) * (K.factorial * (K + l).choose K)
        = K.factorial * (P.choose (K + l) * (K + l).choose K) := by ac_rfl
    _ = K.factorial * (P.choose K * T.choose l) := by rw [h]
    _ = K.factorial * P.choose K * T.choose l := by rw [Nat.mul_assoc])

end BranchingMomentDerivativeDetail

theorem BranchingMomentDerivative : (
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
  let _H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let _W := ρ gW
  let _weylWord := IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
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
  let K := Int.toNat k
  let P := Int.toNat p
  let T := Int.toNat S
  let rise : Int → Nat → Complex :=
    fun x ℓ => (Nat.ascFactorial (Int.toNat x) ℓ : Complex)
  let normSq : V → Real := fun v => Complex.re (form v v)
  let G : Polynomial Complex :=
    Finset.sum (Finset.range (P + 1)) (fun ℓ =>
      Polynomial.C (Complex.ofReal (normSq ((F ^ ℓ) w)) / (Nat.factorial ℓ : Complex) ^ 2) *
        Polynomial.X ^ ℓ)
  Polynomial.eval (-1) (Nat.iterate Polynomial.derivative K G) =
    (Nat.descFactorial P K : Complex) *
      Finset.prod Finset.univ (fun j : Fin n => rise (a j) K / rise (b j) K) *
      Finset.sum (Finset.range (T + 1)) (fun ℓ =>
        (-1 : Complex) ^ ℓ * (Nat.choose T ℓ : Complex) *
          Finset.prod Finset.univ (fun j : Fin n =>
            rise (a j + k) ℓ / rise (b j + k) ℓ))
) :=
(
open scoped BigOperators in
open BranchingMomentDerivativeDetail in
by
  classical
  intro n γ hγ hγnonneg V _ _ _ ρ hirr hpoly htop form hHerm hpos hunitary
    dE hadj F E H gW W weylWord c hc p s S k b a hk μ w hw hμ hhighest
    K P T rise normSq G
  -- Xiao (4) supplies the actual moments of w with the same interlacing,
  -- unit normalization, weight, and Levi-highest hypotheses. The polynomial
  -- in (5) is already truncated at P in the statement. The supplier's
  -- terminal vanishing justifies that cutoff in the article's infinite notation.
  -- Lemma 2 identifies the derivative with the overlap. Here (5) only
  -- evaluates the derivative, so the norm formula suffices.
  have hm := RootStringNormMoments n γ hγ hγnonneg V ρ hirr hpoly htop
    form hHerm hpos hunitary hadj c hc hk w hw hμ hhighest
  have hs (j : Fin n) : 0 ≤ s j := sub_nonneg.mpr (hc j).2
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hs j
  have hP : P = K + T := by
    change p.toNat = k.toNat + S.toNat
    have h : k + S = p := sub_add_cancel p S
    rw [← Int.toNat_add hk hS, h]
  have hb (j : Fin n) : 0 ≤ b j := by
    have h := (hm.2.2.2.2.1 j).2.1
    change (Int.ofNat j.val + 2) ≤ b j at h
    exact le_trans (add_nonneg (Int.natCast_nonneg _) (by decide)) h
  have ha (j : Fin n) : 0 ≤ a j := add_nonneg (hb j) (hs j)
  let coeff : Nat → Complex := fun i =>
    Complex.ofReal (normSq ((F ^ i) w)) / (i.factorial : Complex) ^ 2
  have hcoeff (i : Nat) (hi : i ≤ P) :
      coeff i = (P.choose i : Complex) * ∏ j, rising (a j).toNat i / rising (b j).toNat i := by
    have hip : Int.ofNat i ≤ p := by
      have hp : 0 ≤ p := by
        change 0 ≤ γ 0 - γ 1
        exact sub_nonneg.mpr (hγ (Fin.zero_le _))
      have hcast : (P : Int) = p := Int.toNat_of_nonneg hp
      exact hcast ▸ (Int.ofNat_le.mpr hi)
    exact moment_coefficient a b ha hb P i _ (hm.1 i hip).1
  change Polynomial.eval (-1) (Nat.iterate Polynomial.derivative K
    (∑ i ∈ Finset.range (P + 1), Polynomial.C (coeff i) * Polynomial.X ^ i)) = _
  rw [derivative_sum P K T hP]
  -- In (5), the derivative multiplier and the original binomial coefficient
  -- are combined using Nat.choose_mul. This is the factorial cancellation
  -- written as a product identity. The quotient split uses div_mul_div_comm,
  -- valid even for totalized division. Interlacing also gives positive bases.
  change _ = (P.descFactorial K : Complex) *
    (∏ j, rising (a j).toNat K / rising (b j).toNat K) *
      ∑ l ∈ Finset.range (T + 1), (-1 : Complex) ^ l * (T.choose l : Complex) *
        ∏ j, rising (a j + k).toNat l / rising (b j + k).toNat l
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hlT : l ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hKl : K + l ≤ P := hP ▸ Nat.add_le_add_left hlT K
  rw [hcoeff _ hKl, split_rising_prod]
  have haK (j : Fin n) : (a j + k).toNat = (a j).toNat + K :=
    Int.toNat_add (ha j) hk
  have hbK (j : Fin n) : (b j + k).toNat = (b j).toNat + K :=
    Int.toNat_add (hb j) hk
  simp_rw [haK, hbK]
  rw [mul_right_comm (P.choose (K + l) : Complex), choose_derivative P K T l hP]
  ac_rfl)

#print axioms BranchingMomentDerivative
