import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Localization.FractionRing

def GaussianRectangleEnumeration : Prop :=
  let _qInteger : Nat → Polynomial Rat :=
    fun s => Finset.sum (Finset.range s) (fun i => (Polynomial.X : Polynomial Rat) ^ i)
  let gaussianInt : Nat → Nat → Polynomial Int :=
    Nat.rec (motive := fun _ => Nat → Polynomial Int)
      (fun
        | 0 => 1
        | _ + 1 => 0)
      (fun _ previous => fun
        | 0 => 1
        | k + 1 => previous k + (Polynomial.X : Polynomial Int) ^ (k + 1) * previous (k + 1))
  let gaussian : Nat → Nat → Polynomial Rat :=
    fun u v => Polynomial.map (Int.castRingHom Rat) (gaussianInt u v)
  let P : Nat → Nat → Polynomial Rat :=
    fun b a => gaussian (a + b) b
  let embed := algebraMap (Polynomial Rat) (FractionRing (Polynomial Rat))
  let q := embed Polynomial.X
  (∀ u v : Nat, v ≤ u →
    embed (gaussian u v) =
      Finset.prod (Finset.Icc 1 v) (fun i => (1 - q ^ (u - v + i)) / (1 - q ^ i))) ∧
  (∀ b a n : Nat,
    AddMonoidAlgebra.coeff (P b a) n =
      (Finset.card
        (Finset.filter (fun p : Nat.Partition n => Multiset.card (Nat.Partition.parts p) ≤ b)
          (Nat.Partition.restricted n (fun i => i ≤ a))) : Rat))

#check GaussianRectangleEnumeration
#print axioms GaussianRectangleEnumeration
