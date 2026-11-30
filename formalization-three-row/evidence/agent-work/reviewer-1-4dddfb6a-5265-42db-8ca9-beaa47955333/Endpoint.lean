import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Pi

open scoped Classical
set_option autoImplicit false
noncomputable def endpoint : Prop :=
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let q : Polynomial Rat := Polynomial.X
  let qInteger : Nat → Polynomial Rat :=
    fun s => Finset.sum (Finset.range s) (fun j => q ^ j)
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
  let Triple := { t : Fin 3 → Fin (a + 1) //
    Finset.sum Finset.univ (fun i => (t i).val) = a }
  let coordinateSum (n : Nat) (i : Fin 3) (m : Sym Triple n) : Int :=
    Multiset.sum (Multiset.map (fun t : Triple => Int.ofNat (t.val i).val) (Sym.toMultiset m))
  let withThird (n k : Nat) (m : Sym Triple n) : Multiset Triple :=
    Multiset.filter (fun t : Triple => (t.val 2).val = k) (Sym.toMultiset m)
  let thirdCount (n k : Nat) (m : Sym Triple n) : Nat :=
    Multiset.card (withThird n k m)
  let tripleTerm (n : Nat) (m : Sym Triple n) : Polynomial Rat :=
    q ^ (coordinateSum n 1 m).toNat
  let oneTwo (m : Sym Triple b) : Prop :=
    thirdCount b 2 m = 1 ∧ thirdCount b 0 m = b - 1
  let twoOnes (m : Sym Triple b) : Prop :=
    thirdCount b 1 m = 2 ∧ thirdCount b 0 m = b - 2
  let pairs : Finset (Fin a × Fin a) :=
    Finset.filter (fun p : Fin a × Fin a => p.1 ≤ p.2) Finset.univ
  let pairTerm (p : Fin a × Fin a) : Polynomial Rat := q ^ (p.1.val + p.2.val)
  let pairPolynomial := Finset.sum pairs pairTerm
  (∀ m : Sym Triple b, coordinateSum b 2 m = 2 ↔ oneTwo m ∨ twoOnes m) ∧
  Finset.sum (Finset.filter oneTwo Finset.univ) (tripleTerm b) =
    qInteger (a - 1) * P (b - 1) a ∧
  (∀ m : Sym Triple b, twoOnes m →
    ∃! p : Fin a × Fin a, p ∈ pairs ∧
      Multiset.map (fun t : Triple => (t.val 1).val) (withThird b 1 m) =
        Multiset.ofList [p.1.val, p.2.val]) ∧
  pairPolynomial = gaussian (a + 1) 2 ∧
  (∀ j : Fin a, pairTerm (j, j) = q ^ (2 * j.val)) ∧
  Finset.sum (Finset.filter (fun m : Sym Triple (b - 2) =>
    coordinateSum (b - 2) 2 m = 0) Finset.univ) (tripleTerm (b - 2)) = P (b - 2) a ∧
  Finset.sum (Finset.filter twoOnes Finset.univ) (tripleTerm b) =
    pairPolynomial * P (b - 2) a

#check endpoint
