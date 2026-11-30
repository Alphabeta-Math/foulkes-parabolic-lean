import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Basic.Complex.Basic

def reviewedEndpoint : Prop :=
  ∀ (S : Nat) (Q : Polynomial Complex), Polynomial.degree Q ≤ (S : WithBot Nat) → Finset.sum (Finset.range (S + 1)) (fun ℓ => (-1 : Complex) ^ ℓ * (Nat.choose S ℓ : Complex) * Polynomial.eval (ℓ : Complex) Q) = (-1 : Complex) ^ S * (Nat.factorial S : Complex) * AddMonoidAlgebra.coeff Q S

example (Q : Polynomial Complex) (S : Nat) : AddMonoidAlgebra.coeff Q S = Q.coeff S := rfl
#check reviewedEndpoint
