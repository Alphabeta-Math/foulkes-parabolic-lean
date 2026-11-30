import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.W.Basic

def KohTreeExpansion : Prop :=
  let Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
  let Branch := fun label : Label => Fin label.1
  let Tree := WType Branch
  let nodeRule := fun (label : Label) (childTypes : Branch label → Nat → Nat → Prop)
      (n k : Nat) =>
    let arity := label.1
    let c := label.2.1
    let d := label.2.2.1
    let parts := Nat.Partition.parts label.2.2.2
    c = n ∧ d = k ∧
      (if arity = 0 then
        d = 1 ∧ parts = {1}
      else
        2 ≤ d ∧
        let sizes := Multiset.toFinset parts
        ∃ h : Finset.card sizes = arity, ∀ i : Branch label,
          let j := Finset.orderEmbOfFin sizes h i
          let columnSum := Finset.sum (Finset.range j) (fun h =>
            Multiset.card (Multiset.filter (fun p => h < p) parts))
          let childC := (Int.ofNat c + 2) * Int.ofNat j - 2 * Int.ofNat columnSum
          0 ≤ childC ∧ childTypes i (Int.toNat childC) (Multiset.count j parts))
  let isKohTree : Tree → Nat → Nat → Prop :=
    WType.elim (Nat → Nat → Prop) (fun node => nodeRule node.1 node.2)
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
  let leafLabels : Tree → Multiset Nat :=
    WType.elim (Multiset Nat) (fun node =>
      if node.1.1 = 0 then {node.1.2.1}
      else Finset.sum (Finset.univ : Finset (Branch node.1)) node.2)
  ∀ (n k : Nat), 1 ≤ k →
    ∃ trees : Finset Tree,
      (∀ T : Tree, T ∈ trees ↔ isKohTree T n k) ∧
      (∀ T ∈ trees, ∃ shift : Nat, 2 * shift + Multiset.sum (leafLabels T) = n * k) ∧
      gaussian (n + k) k =
        Finset.sum trees (fun T =>
          (Polynomial.X : Polynomial Rat) ^ ((n * k - Multiset.sum (leafLabels T)) / 2) *
            Multiset.prod (Multiset.map (fun d => qInteger (d + 1)) (leafLabels T)))

#print axioms KohTreeExpansion
