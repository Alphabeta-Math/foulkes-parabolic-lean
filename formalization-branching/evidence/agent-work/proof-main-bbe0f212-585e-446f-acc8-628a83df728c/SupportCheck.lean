import FoulkesBranching.RootStringNormMoments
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
  <;> ring

private theorem split_rising_prod {ι : Type*} [Fintype ι] (a b : ι → Nat)
    (hb : ∀ j, 0 < b j) (K l : Nat) :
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
  rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finset_sum]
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
  rw [Nat.add_comm l K, Nat.add_sub_cancel_left, mul_assoc]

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
