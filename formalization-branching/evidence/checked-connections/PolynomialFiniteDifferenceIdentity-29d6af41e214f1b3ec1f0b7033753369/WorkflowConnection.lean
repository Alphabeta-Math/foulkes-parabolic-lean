import Mathlib.Algebra.Group.ForwardDiff
import FiniteDifference

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem LeanWorkflowCheckedConnection : (∀ (S : Nat) (Q : Polynomial Complex), Polynomial.degree Q ≤ (S : WithBot Nat) → Finset.sum (Finset.range (S + 1)) (fun ℓ => (-1 : Complex) ^ ℓ * (Nat.choose S ℓ : Complex) * Polynomial.eval (ℓ : Complex) Q) = (-1 : Complex) ^ S * (Nat.factorial S : Complex) * AddMonoidAlgebra.coeff Q S) :=
(by
  intro S Q hQ
  exact FoulkesBranchingProbe.alternating_binomial_eval Q S (Polynomial.natDegree_le_of_degree_le hQ))
