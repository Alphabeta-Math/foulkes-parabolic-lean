import Mathlib.RingTheory.Polynomial.Pochhammer

noncomputable def RisingFactorial :
    (∀ (R : Type*) [Semiring R], Nat → Polynomial R) :=
  (@ascPochhammer)

example (R : Type*) [Semiring R] : RisingFactorial R 0 = 1 :=
  ascPochhammer_zero R

example (R : Type*) [Semiring R] (n : Nat) :
    RisingFactorial R (n + 1) =
      RisingFactorial R n * (Polynomial.X + (n : Polynomial R)) :=
  ascPochhammer_succ_right R n

example (R : Type*) [Semiring R] : RisingFactorial R 1 = Polynomial.X :=
  ascPochhammer_one R

example (R : Type*) [Semiring R] :
    RisingFactorial R 2 = Polynomial.X * (Polynomial.X + 1) := by
  rw [RisingFactorial, ascPochhammer_succ_right, ascPochhammer_one, Nat.cast_one]

#print axioms RisingFactorial
