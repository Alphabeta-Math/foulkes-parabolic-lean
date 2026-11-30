import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.W.Basic

def MarkedKohTreePairs : Prop :=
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
  let leafLabels : Tree → List Nat :=
    WType.elim (List Nat) (fun node =>
      if node.1.1 = 0 then [node.1.2.1]
      else List.flatten (List.ofFn node.2))
  let admissible := fun (labels : List Nat) (marks : List Int) (D t : Int) =>
    List.length marks = List.length labels ∧
      List.head? marks = Option.some 0 ∧
      (∃ shift : Nat, 2 * Int.ofNat shift + Int.ofNat (List.sum labels) = D ∧
        List.getLast? marks = Option.some (t - Int.ofNat shift)) ∧
      (∀ i : Nat, i + 1 < List.length labels →
        let k := List.getD marks i 0
        let next := List.getD marks (i + 1) 0
        k ≤ next ∧
          next - k ≤ min (Int.ofNat (List.sum (List.take (i + 1) labels)) - 2 * k)
            (Int.ofNat (List.getD labels (i + 1) 0)))
  ∀ a b r : Nat, 4 ≤ a → 4 ≤ b → 2 ≤ r → 2 * r + 2 ≤ a * b →
    let D := Int.ofNat (a * b) - 6
    let t := Int.ofNat r - 2
    ∃ markedPairs : Finset (Tree × Tree × List Int),
      ∀ (first second : Tree) (marks : List Int),
        (first, second, marks) ∈ markedPairs ↔
          isKohTree first (b - 3) 2 ∧ isKohTree second (a - 2) b ∧
            admissible (leafLabels first ++ leafLabels second) marks D t

#print axioms MarkedKohTreePairs
