import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic

namespace FoulkesThreeRow

theorem KohTreeType :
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
  let leafLabel : Tree → Option Nat := fun tree =>
    let label := (WType.toSigma tree).1
    if label.1 = 0 then Option.some label.2.1 else Option.none
  ∀ (n k c d arity : Nat) (mu : Nat.Partition d) (children : Fin arity → Tree),
    let label : Label := (arity, c, ⟨d, mu⟩)
    let tree : Tree := WType.mk label children
    (isKohTree tree n k ↔ nodeRule label (fun i => isKohTree (children i)) n k) ∧
      leafLabel tree = (if arity = 0 then Option.some c else Option.none) := by
  -- Article §3 and PPS Definition 3.2(i)–(ii) give the leaf and nonleaf rules.
  -- The WType fold uses Fin-indexed children in increasing part-size order.
  -- The width is computed in Int so the nonnegative-width check precedes conversion.
  intro Label Branch Tree nodeRule isKohTree leafLabel n k c d arity mu children
  -- The fold passes the recursively computed predicates to the node rule.
  -- The root projection returns the constructor label used by the leaf test.
  exact And.intro Iff.rfl rfl

#print axioms KohTreeType

end FoulkesThreeRow
