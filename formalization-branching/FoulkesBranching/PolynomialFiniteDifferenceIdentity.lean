import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic

set_option maxHeartbeats 2000000

open Finset Polynomial
open scoped fwdDiff
namespace FoulkesBranchingProbe
variable {R : Type*} [CommRing R]
/-- For a polynomial Q of degree at most n, its n-th signed binomial sum
at the nonnegative integers is n! times the coefficient of X^n. -/
theorem signed_binomial_eval (P : Polynomial R) (n : ℕ) (hn : P.natDegree ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ (n - i) * (n.choose i : R) * P.eval (i : R) =
      (n.factorial : R) * P.coeff n := by
  rcases lt_or_eq_of_le hn with hlt | heq
  · have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hlt) (0 : R)
    simp only [fwdDiff_iter_eq_sum_shift, zero_add, nsmul_eq_mul, mul_one,
      Pi.zero_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast] at h
    rw [P.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    exact h
  · have h := congrFun P.fwdDiff_iter_degree_eq_factorial (0 : R)
    rw [heq] at h
    simp only [fwdDiff_iter_eq_sum_shift, zero_add, nsmul_eq_mul, mul_one,
      Pi.smul_apply, smul_eq_mul, Pi.natCast_apply, zsmul_eq_mul, Int.cast_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at h
    simpa only [Polynomial.leadingCoeff, heq, mul_comm] using h
/-- The same finite-difference identity with sign (-1)^i, as in the English note. -/
theorem alternating_binomial_eval (P : Polynomial R) (n : ℕ) (hn : P.natDegree ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * (n.choose i : R) * P.eval (i : R) =
      (-1 : R) ^ n * (n.factorial : R) * P.coeff n := by
  have h := congrArg (fun x : R => (-1 : R)^n * x) (signed_binomial_eval P n hn)
  rw [Finset.mul_sum] at h
  calc
    _ = ∑ i ∈ Finset.range (n+1), (-1 : R)^n *
        ((-1 : R)^(n-i) * (n.choose i : R) * P.eval (i : R)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hs : (-1 : R)^n * (-1 : R)^(n-i) = (-1 : R)^i := by
        conv_lhs => lhs; rw [← Nat.sub_add_cancel hi', pow_add]
        have hsquare : (-1 : R)^(n-i) * (-1 : R)^(n-i) = 1 := by
          rw [← mul_pow]; simp
        calc
          _ = ((-1 : R)^(n-i) * (-1 : R)^(n-i)) * (-1 : R)^i := by ring
          _ = (-1 : R)^i := by rw [hsquare, one_mul]
      rw [← mul_assoc, ← mul_assoc, hs]
    _ = _ := by simpa only [mul_assoc] using h
end FoulkesBranchingProbe


theorem PolynomialFiniteDifferenceIdentity : (∀ (S : Nat) (Q : Polynomial Complex), Polynomial.degree Q ≤ (S : WithBot Nat) → Finset.sum (Finset.range (S + 1)) (fun ℓ => (-1 : Complex) ^ ℓ * (Nat.choose S ℓ : Complex) * Polynomial.eval (ℓ : Complex) Q) = (-1 : Complex) ^ S * (Nat.factorial S : Complex) * AddMonoidAlgebra.coeff Q S) :=
(by
  intro S Q hQ
  exact FoulkesBranchingProbe.alternating_binomial_eval Q S (Polynomial.natDegree_le_of_degree_le hQ))
