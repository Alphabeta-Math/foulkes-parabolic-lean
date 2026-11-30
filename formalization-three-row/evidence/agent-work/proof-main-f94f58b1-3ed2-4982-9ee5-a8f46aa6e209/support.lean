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
