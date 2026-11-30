import Mathlib.Data.Nat.Choose.Vandermonde

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem LeanWorkflowCheckedConnection : (∀ (m n k : Nat), Nat.choose (m + n) k = Finset.sum (Finset.range (k + 1)) (fun i => Nat.choose m i * Nat.choose n (k - i))) :=
(by
  intro m n k
  simpa only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using Nat.add_choose_eq m n k)
