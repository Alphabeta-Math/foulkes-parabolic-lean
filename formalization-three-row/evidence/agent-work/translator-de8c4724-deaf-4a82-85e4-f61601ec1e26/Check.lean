import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.RingTheory.Localization.FractionRing

def GaussianRationalIdentities : Prop :=
  ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
    let qInteger : Nat → Polynomial Rat :=
      fun s => Finset.sum (Finset.range s) (fun j => (Polynomial.X : Polynomial Rat) ^ j)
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
    let P : Nat → Nat → Polynomial Rat := fun n c => gaussian (c + n) n
    let embed := algebraMap (Polynomial Rat) (FractionRing (Polynomial Rat))
    let q := embed Polynomial.X
    embed (qInteger (a - 1) * P (b - 1) a + gaussian (a + 1) 2 * P (b - 2) a)
        - (1 + q⁻¹) * embed (qInteger a * P (b - 1) a)
        + q⁻¹ * embed (P b a)
      = embed ((Polynomial.X : Polynomial Rat) ^ 2 * gaussian (b - 1) 2 *
          gaussian (a + b - 2) b)
