import Mathlib.RingTheory.Polynomial.Pochhammer

open Polynomial

noncomputable def reviewedEndpoint : ∀ (R : Type*) [Semiring R], Nat → Polynomial R :=
  @ascPochhammer

example (R : Type*) [Semiring R] : reviewedEndpoint R 0 = 1 :=
  ascPochhammer_zero R

example (R : Type*) [Semiring R] (n : ℕ) :
    reviewedEndpoint R (n + 1) = reviewedEndpoint R n * (X + (n : Polynomial R)) :=
  ascPochhammer_succ_right R n

example (R : Type*) [Semiring R] : reviewedEndpoint R 1 = X :=
  ascPochhammer_one R

example (R : Type*) [Semiring R] :
    reviewedEndpoint R 2 = X * (X + 1) := by
  simpa only [reviewedEndpoint, ascPochhammer_one, Nat.cast_one] using
    ascPochhammer_succ_right R 1

#print axioms reviewedEndpoint
