import Mathlib.RingTheory.Polynomial.Pochhammer

noncomputable def endpoint : ∀ (R : Type*) [Semiring R], Nat → Polynomial R :=
  @ascPochhammer

example (R : Type*) [Semiring R] : endpoint R 0 = 1 :=
  ascPochhammer_zero R

example (R : Type*) [Semiring R] (n : Nat) :
    endpoint R (n + 1) = endpoint R n * (Polynomial.X + (n : Polynomial R)) :=
  ascPochhammer_succ_right R n

example (R : Type*) [Semiring R] : endpoint R 1 = Polynomial.X :=
  ascPochhammer_one R

example (R : Type*) [Semiring R] :
    endpoint R 2 = Polynomial.X * (Polynomial.X + 1) := by
  simpa only [endpoint, ascPochhammer_one, Nat.cast_one] using
    ascPochhammer_succ_right R 1

#print axioms endpoint
