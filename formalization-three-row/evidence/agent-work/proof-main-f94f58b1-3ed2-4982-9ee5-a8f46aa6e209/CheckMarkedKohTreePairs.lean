import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.KohTreeType
import FoulkesThreeRow.KohTreeExpansion

set_option maxHeartbeats 2000000

namespace MarkedKohTreePairsProof

private abbrev Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
private abbrev Branch (label : Label) := Fin label.1
private abbrev Tree := WType Branch

private abbrev orderedLabels : Tree → List Nat :=
  WType.elim (List Nat) (fun node =>
    if node.1.1 = 0 then [node.1.2.1] else List.flatten (List.ofFn node.2))

private abbrev unorderedLabels : Tree → Multiset Nat :=
  WType.elim (Multiset Nat) (fun node =>
    if node.1.1 = 0 then {node.1.2.1}
    else Finset.sum (Finset.univ : Finset (Branch node.1)) node.2)

private theorem flattenOfFn_multiset {n : Nat} (children : Fin n → List Nat) :
    (↑(List.ofFn children).flatten : Multiset Nat) =
      Finset.sum Finset.univ (fun i => (↑(children i) : Multiset Nat)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, ← Multiset.coe_add, Fin.sum_univ_succ]
    rw [ih]

private theorem orderedLabels_multiset (tree : Tree) :
    (↑(orderedLabels tree) : Multiset Nat) = unorderedLabels tree := by
  induction tree with
  | mk label children ih =>
    simp only [orderedLabels, unorderedLabels, WType.elim]
    split
    · rfl
    · rw [flattenOfFn_multiset]
      exact Finset.sum_congr rfl (fun i _ => ih i)

private theorem orderedLabels_sum (tree : Tree) :
    (orderedLabels tree).sum = (unorderedLabels tree).sum := by
  rw [← orderedLabels_multiset, Multiset.sum_coe]

private noncomputable def boundedLists (length : Nat) (t : Int) : Finset (List Int) :=
  Finset.univ.image (fun f : Fin length → Fin (t.toNat + 1) =>
    List.ofFn (fun i => Int.ofNat (f i).val))

private theorem mem_boundedLists {marks : List Int} {t : Int}
    (bounds : ∀ i < marks.length, 0 ≤ marks.getD i 0 ∧ marks.getD i 0 ≤ t) :
    marks ∈ boundedLists marks.length t := by
  let encode (i : Fin marks.length) : Fin (t.toNat + 1) :=
    ⟨(marks.getD i 0).toNat, by
      have hi := (bounds i i.isLt).2
      omega⟩
  refine Finset.mem_image.mpr ⟨encode, Finset.mem_univ _, ?_⟩
  apply List.ext_getElem
  · rw [List.length_ofFn]
  · intro i _ hi
    rw [List.getElem_ofFn]
    change ((marks.getD i 0).toNat : Int) = marks[i]
    exact (Int.toNat_of_nonneg (bounds i hi).1).trans (List.getD_eq_getElem marks 0 hi)

private theorem markBounds {marks : List Int} {last t : Int}
    (head : marks.head? = some 0) (tail : marks.getLast? = some last)
    (step : ∀ i, i + 1 < marks.length → marks.getD i 0 ≤ marks.getD (i + 1) 0)
    (ht : last ≤ t) :
    ∀ i < marks.length, 0 ≤ marks.getD i 0 ∧ marks.getD i 0 ≤ t := by
  intro i hi
  have chain (j k : Nat) (hjk : j ≤ k) (hk : k < marks.length) :
      marks.getD j 0 ≤ marks.getD k 0 := by
    induction k with
    | zero =>
      have : j = 0 := by omega
      rw [this]
    | succ k ih =>
      by_cases hj : j ≤ k
      · exact (ih hj (by omega)).trans (step k hk)
      · have : j = k + 1 := by omega
        rw [this]
  have hzero : 0 < marks.length := by omega
  have hlast : marks.length - 1 < marks.length := by omega
  have firstMark : marks.getD 0 0 = 0 := by
    simpa only [List.head?_eq_getElem?, List.getElem?_eq_getElem hzero,
      Option.some.injEq, ← List.getD_eq_getElem marks 0 hzero] using head
  have lastMark : marks.getD (marks.length - 1) 0 = last := by
    simpa only [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast,
      Option.some.injEq, ← List.getD_eq_getElem marks 0 hlast] using tail
  refine ⟨?_, ?_⟩
  · simpa only [firstMark] using chain 0 i (Nat.zero_le i) hi
  · exact (chain i (marks.length - 1) (by omega) hlast).trans (lastMark ▸ ht)

end MarkedKohTreePairsProof

theorem MarkedKohTreePairs : (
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
) :=
(by
  classical
  intro Label Branch Tree nodeRule isKohTree leafLabels admissible a b r ha hb hr hab D t
  -- Article §3 and the first step of Theorem 5. Apply the finite-tree and shift clauses
  -- of KohTreeExpansion at the two root types. Its validity predicate agrees
  -- definitionally with the ordered child rule checked in KohTreeType.
  -- Article §5 records the 2020 NSF preprint defect in Dörfler–Ikenmeyer–Panova,
  -- Prop. 4.5 (p. 10) and Prop. 4.8 (p. 12). A repeated third-weight-one monomial
  -- contributes q^(2j) at second weight j, giving [a] at q². For a = b = 4 and
  -- λ = (11,3,2) the six weight terms give 14 - 10 - 9 + 5 + 4 - 3 = 1, versus
  -- the printed value 3. Article Lemma 2 incorporates the correction.
  -- https://par.nsf.gov/servlets/purl/10173796
  obtain ⟨firstTrees, firstSpec, firstShift, _⟩ := KohTreeExpansion (b - 3) 2 (by decide)
  obtain ⟨secondTrees, secondSpec, secondShift, _⟩ := KohTreeExpansion (a - 2) b (by omega)
  let treePairs : Finset (Tree × Tree) := firstTrees.product secondTrees
  have pairShift (p : {p // p ∈ treePairs}) :
      ∃ s : Nat, 2 * (s : Int) + ((leafLabels p.1.1 ++ leafLabels p.1.2).sum : Int) = D := by
    obtain ⟨hfirst, hsecond⟩ := Finset.mem_product.mp p.2
    obtain ⟨s₁, hs₁⟩ := firstShift _ hfirst
    obtain ⟨s₂, hs₂⟩ := secondShift _ hsecond
    -- The expansion forgets leaf order. The depth-first list has the same sum
    -- by structural induction, so the two natural shifts give the required δ.
    change 2 * s₁ + (MarkedKohTreePairsProof.unorderedLabels p.1.1).sum = (b - 3) * 2 at hs₁
    change 2 * s₂ + (MarkedKohTreePairsProof.unorderedLabels p.1.2).sum = (a - 2) * b at hs₂
    refine ⟨s₁ + s₂, ?_⟩
    change 2 * ((s₁ + s₂ : Nat) : Int) +
      ((MarkedKohTreePairsProof.orderedLabels p.1.1 ++
        MarkedKohTreePairsProof.orderedLabels p.1.2).sum : Int) = (a * b : Nat) - 6
    rw [List.sum_append, MarkedKohTreePairsProof.orderedLabels_sum,
      MarkedKohTreePairsProof.orderedLabels_sum]
    have h₁ : 2 * (s₁ : Int) + ((MarkedKohTreePairsProof.unorderedLabels p.1.1).sum : Int) =
        ((b - 3 : Nat) : Int) * 2 := by exact_mod_cast hs₁
    have h₂ : 2 * (s₂ : Int) + ((MarkedKohTreePairsProof.unorderedLabels p.1.2).sum : Int) =
        ((a - 2 : Nat) : Int) * b := by exact_mod_cast hs₂
    push_cast [Nat.cast_sub (show 3 ≤ b by omega), Nat.cast_sub (show 2 ≤ a by omega)] at h₁ h₂ ⊢
    linarith
  let labels (p : {p // p ∈ treePairs}) := leafLabels p.1.1 ++ leafLabels p.1.2
  let shift (p : {p // p ∈ treePairs}) := Classical.choose (pairShift p)
  have shiftSpec (p : {p // p ∈ treePairs}) :
      2 * Int.ofNat (shift p) + Int.ofNat (labels p).sum = D :=
    Classical.choose_spec (pairShift p)
  let markRule (p : {p // p ∈ treePairs}) (marks : List Int) :=
    marks.length = (labels p).length ∧ marks.head? = some 0 ∧
    marks.getLast? = some (t - (shift p : Int)) ∧
    ∀ i : Nat, i + 1 < (labels p).length →
      let k := marks.getD i 0
      let next := marks.getD (i + 1) 0
      k ≤ next ∧
        next - k ≤ min (Int.ofNat (List.sum (List.take (i + 1) (labels p))) - 2 * k)
          (Int.ofNat ((labels p).getD (i + 1) 0))
  have rule_iff (p : {p // p ∈ treePairs}) (marks : List Int) :
      markRule p marks ↔ admissible (labels p) marks D t := by
    constructor
    · rintro ⟨hlen, hhead, hlast, hstep⟩
      exact ⟨hlen, hhead, ⟨shift p, shiftSpec p, hlast⟩, hstep⟩
    · rintro ⟨hlen, hhead, ⟨s, hs, hlast⟩, hstep⟩
      have heq : s = shift p := by
        have hcenter : 2 * Int.ofNat s + Int.ofNat (labels p).sum =
            2 * Int.ofNat (shift p) + Int.ofNat (labels p).sum :=
          (show 2 * Int.ofNat s + Int.ofNat (labels p).sum = D from hs).trans (shiftSpec p).symm
        apply Int.ofNat.inj
        linarith only [hcenter]
      exact ⟨hlen, hhead, heq ▸ hlast, hstep⟩
  -- Article §3 marking inequalities and Theorem 5's negative-target case.
  -- Each mark is between zero and the last mark, which is at most t.
  -- Use finite coordinate functions to enumerate lists, then apply the exact
  -- marking rule as a filter. The same membership proof covers an empty fibre.
  let fibre (p : {p // p ∈ treePairs}) :=
    (MarkedKohTreePairsProof.boundedLists (labels p).length t).filter (markRule p)
  have mem_fibre (p : {p // p ∈ treePairs}) (marks : List Int) :
      marks ∈ fibre p ↔ admissible (labels p) marks D t := by
    change marks ∈ (MarkedKohTreePairsProof.boundedLists (labels p).length t).filter
      (markRule p) ↔ admissible (labels p) marks D t
    rw [Finset.mem_filter, ← rule_iff]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨hlen, hhead, hlast, hstep⟩ := h
    rw [← hlen]
    apply MarkedKohTreePairsProof.mem_boundedLists
    apply MarkedKohTreePairsProof.markBounds hhead hlast
    · intro i hi
      exact (hstep i (hlen ▸ hi)).1
    · omega
  let tagged (p : {p // p ∈ treePairs}) : Finset (Tree × Tree × List Int) :=
    (fibre p).image (fun marks => (p.1.1, p.1.2, marks))
  -- Article Theorem 5's final finiteness step. Index fibres by the product of
  -- the two finite tree sets. Membership preserves both tree positions.
  refine ⟨treePairs.attach.biUnion tagged, ?_⟩
  intro first second marks
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, _, hp⟩
    change (first, second, marks) ∈ (fibre p).image (fun m => (p.1.1, p.1.2, m)) at hp
    obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hp
    injection heq with firstEq restEq
    injection restEq with secondEq marksEq
    subst first
    subst second
    subst marks
    obtain ⟨hfirst, hsecond⟩ := Finset.mem_product.mp p.2
    exact ⟨(firstSpec _).mp hfirst, (secondSpec _).mp hsecond, (mem_fibre p _).mp hm⟩
  · rintro ⟨hfirst, hsecond, hm⟩
    let p : {p // p ∈ treePairs} :=
      ⟨(first, second), Finset.mem_product.mpr ⟨(firstSpec _).mpr hfirst, (secondSpec _).mpr hsecond⟩⟩
    refine ⟨p, Finset.mem_attach _ _, ?_⟩
    exact Finset.mem_image.mpr ⟨marks, (mem_fibre p marks).mpr hm, rfl⟩)

#print axioms KohTreeType
#print axioms KohTreeExpansion
#print axioms MarkedKohTreePairs
