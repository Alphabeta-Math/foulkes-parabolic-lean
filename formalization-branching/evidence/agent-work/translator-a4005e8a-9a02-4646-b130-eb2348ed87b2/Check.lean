import Mathlib.Data.Nat.Choose.Vandermonde

theorem VandermondeIdentity :
    ∀ (m n k : Nat), Nat.choose (m + n) k =
      Finset.sum (Finset.range (k + 1)) (fun i => Nat.choose m i * Nat.choose n (k - i)) := by
  intro m n k
  exact (Nat.add_choose_eq m n k).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose m i * Nat.choose n j) k)

#print axioms VandermondeIdentity
