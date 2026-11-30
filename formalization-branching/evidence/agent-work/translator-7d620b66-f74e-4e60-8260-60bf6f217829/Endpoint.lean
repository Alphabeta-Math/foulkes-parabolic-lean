import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Basic.Complex.Basic

def PolynomialFiniteDifferenceIdentity : Prop :=
  ∀ (S : Nat) (Q : Polynomial Complex), Polynomial.degree Q ≤ (S : WithBot Nat) →
    Finset.sum (Finset.range (S + 1)) (fun ℓ =>
      (-1 : Complex) ^ ℓ * (Nat.choose S ℓ : Complex) * Polynomial.eval (ℓ : Complex) Q) =
    (-1 : Complex) ^ S * (Nat.factorial S : Complex) * AddMonoidAlgebra.coeff Q S

#check @Polynomial.natDegree_le_iff_degree_le Complex _
#check fwdDiff_iter_eq_sum_shift (1 : Complex) (G := Complex)
#check @Polynomial.fwdDiff_iter_eq_zero_of_degree_lt Complex _
#check @Polynomial.fwdDiff_iter_degree_eq_factorial Complex _
