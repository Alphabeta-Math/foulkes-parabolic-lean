import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Order.Interval.Finset.Nat

def QIntegerProductDecomposition : Prop :=
  let qInteger : Nat → Polynomial Rat :=
    fun s => Finset.sum (Finset.range s) (fun j => (Polynomial.X : Polynomial Rat) ^ j)
  ∀ L M : Nat,
    qInteger (L + 1) * qInteger (M + 1) =
      Finset.sum (Finset.Icc 0 (Nat.min L M))
        (fun i => (Polynomial.X : Polynomial Rat) ^ i * qInteger (L + M - 2 * i + 1))

#print axioms QIntegerProductDecomposition
