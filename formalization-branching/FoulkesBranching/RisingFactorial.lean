import Mathlib.RingTheory.Polynomial.Pochhammer

set_option maxHeartbeats 2000000

noncomputable def RisingFactorial : (∀ (R : Type*) [Semiring R], Nat → Polynomial R) :=
(@ascPochhammer)
