import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

#check (∀ (m n k : Nat), Nat.choose (m + n) k = Finset.sum (Finset.range (k + 1)) (fun i => Nat.choose m i * Nat.choose n (k - i)))
#check Finset.mem_range_succ_iff
#check Finset.card_powersetCard
#check Nat.choose_eq_zero_of_lt
