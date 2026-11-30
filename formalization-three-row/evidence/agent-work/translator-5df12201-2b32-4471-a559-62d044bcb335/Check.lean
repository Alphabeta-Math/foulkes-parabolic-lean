import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Preorder.Chain
import Mathlib.Data.Finset.Prod

set_option autoImplicit false

def TwoRowRectangleChainDecomposition : Prop :=
  let qInteger : Nat → Polynomial Rat :=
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
  let q : Polynomial Rat := Polynomial.X
  ∀ c : Nat,
    let rectangle : Finset (Nat × Nat) :=
      Finset.filter (fun p : Nat × Nat => p.2 ≤ p.1)
        (Finset.product (Finset.Icc 0 c) (Finset.Icc 0 c))
    let indices := Finset.range (c / 2 + 1)
    let chain : Nat → Finset (Nat × Nat) := fun j =>
      Finset.image (fun x => (x, j)) (Finset.Icc j (c - j)) ∪
        Finset.image (fun y => (c - j, y)) (Finset.Ioc j (c - j))
    (∀ (p : Nat × Nat) (j : Nat),
      (j ∈ indices ∧ p ∈ chain j) ↔
        p ∈ rectangle ∧ j = Min.min p.2 (c - p.1)) ∧
    (∀ j ∈ indices,
      IsChain (fun p r : Nat × Nat => p.1 ≤ r.1 ∧ p.2 ≤ r.2) (↑(chain j) : Set (Nat × Nat)) ∧
        Finset.sum (chain j) (fun p => q ^ (p.1 + p.2)) =
          q ^ (2 * j) * qInteger (2 * c - 4 * j + 1)) ∧
    gaussian (c + 2) 2 =
      Finset.sum indices (fun j => q ^ (2 * j) * qInteger (2 * c - 4 * j + 1))

#print axioms TwoRowRectangleChainDecomposition
