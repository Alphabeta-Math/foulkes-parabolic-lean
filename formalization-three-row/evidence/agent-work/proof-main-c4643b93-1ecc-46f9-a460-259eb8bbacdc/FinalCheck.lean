import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.MarkedKohTreePairs
import FoulkesThreeRow.QIntegerProductDecomposition
import FoulkesThreeRow.KohTreeExpansion

set_option maxHeartbeats 2000000

namespace QIntegerProductMarkingProof

open scoped BigOperators

private abbrev stepAt (labels : List Nat) (marks : List Int) (i : Nat) :=
  let k := marks.getD i 0
  let next := marks.getD (i + 1) 0
  k ≤ next ∧ next - k ≤ min (Int.ofNat (labels.take (i + 1)).sum - 2 * k)
    (Int.ofNat (labels.getD (i + 1) 0))

private abbrev stepOK (labels : List Nat) (marks : List Int) :=
  ∀ i : Nat, i + 1 < labels.length → stepAt labels marks i

private abbrev prefixOK (labels : List Nat) (marks : List Int) :=
  marks.length = labels.length ∧ marks.head? = some 0 ∧ stepOK labels marks

private abbrev endMark (marks : List Int) : Nat := (marks.getLastD 0).toNat

private theorem getD_snoc {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem getD_last {xs : List Int} :
    xs.getD (xs.length - 1) 0 = xs.getLastD 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  rfl

-- The p. 3 inequalities split into the existing prefix and the one new step.
private theorem prefix_snoc {labels : List Nat} {marks : List Int}
    {d : Nat} {x : Int} (h : marks.length = labels.length) (hn : marks ≠ []) :
    prefixOK (labels ++ [d]) (marks ++ [x]) ↔
      prefixOK labels marks ∧ marks.getLastD 0 ≤ x ∧
        x - marks.getLastD 0 ≤ min (Int.ofNat labels.sum - 2 * marks.getLastD 0)
          ((d : Int)) := by
  have hp : 0 < labels.length := by
    rw [← h]
    exact List.length_pos_iff.mpr hn
  have old (i : Nat) (hi : i + 1 < labels.length) :
      stepAt (labels ++ [d]) (marks ++ [x]) i ↔ stepAt labels marks i := by
    dsimp only [stepAt]
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega),
      List.take_append_of_le_length (by omega), List.getD_append _ _ _ _ hi]
  have new :
      stepAt (labels ++ [d]) (marks ++ [x]) (labels.length - 1) ↔
        marks.getLastD 0 ≤ x ∧ x - marks.getLastD 0 ≤
          min (Int.ofNat labels.sum - 2 * marks.getLastD 0) (d : Int) := by
    dsimp only [stepAt]
    rw [show labels.length - 1 + 1 = labels.length by omega,
      List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _),
      getD_snoc, ← h, getD_snoc,
      List.getD_append _ _ _ _ (by omega), getD_last]
    rfl
  simp only [prefixOK, List.length_append, List.length_cons, List.length_nil,
    List.head?_append_of_ne_nil _ hn, h, true_and]
  constructor
  · rintro ⟨hh, hs⟩
    refine ⟨⟨hh, fun i hi => (old i hi).mp (hs i ?_)⟩, new.mp (hs _ ?_)⟩
    · simp only [List.length_append, List.length_singleton]
      omega
    · simp only [List.length_append, List.length_singleton]
      omega
  · rintro ⟨⟨hh, hs⟩, hx⟩
    refine ⟨hh, fun i hi => ?_⟩
    simp only [List.length_append, List.length_singleton] at hi
    by_cases ho : i + 1 < labels.length
    · exact (old i ho).mpr (hs i ho)
    · have he : i = labels.length - 1 := by omega
      subst i
      exact new.mpr hx


private noncomputable abbrev qInteger (s : Nat) : Polynomial Rat :=
  ∑ j ∈ Finset.range s, (Polynomial.X : Polynomial Rat) ^ j

private noncomputable abbrev term (width : Nat) (marks : List Int) : Polynomial Rat :=
  (Polynomial.X : Polynomial Rat) ^ endMark marks *
    qInteger (width - 2 * endMark marks + 1)

private def appendMark (marks : List Int) : Nat ↪ List Int where
  toFun i := marks ++ [((endMark marks + i : Nat) : Int)]
  inj' := by
    intro i j hij
    change marks ++ [((endMark marks + i : Nat) : Int)] =
      marks ++ [((endMark marks + j : Nat) : Int)] at hij
    have hx := (List.append_inj hij rfl).2
    simp only [List.cons.injEq, and_true] at hx
    omega

private abbrev choices (width d : Nat) (marks : List Int) : Finset Nat :=
  Finset.Icc 0 (min (width - 2 * endMark marks) d)

private abbrev extensions (width d : Nat) (marks : List Int) : Finset (List Int) :=
  (choices width d marks).map (appendMark marks)

private theorem appendMark_end (marks : List Int) (i : Nat) :
    endMark (appendMark marks i) = endMark marks + i := by
  change ((marks ++ [((endMark marks + i : Nat) : Int)]).getLastD 0).toNat = _
  rw [List.getLastD_eq_getLast?, List.getLast?_append]
  exact Int.toNat_natCast _

private theorem mark_choice_iff {width d : Nat} {marks : List Int}
    (hp : 0 ≤ marks.getLastD 0) (hb : 2 * endMark marks ≤ width) (x : Int) :
    (∃ i ∈ choices width d marks, ((endMark marks + i : Nat) : Int) = x) ↔
      marks.getLastD 0 ≤ x ∧
        x - marks.getLastD 0 ≤ min ((width : Int) - 2 * marks.getLastD 0) ((d : Int)) := by
  have hcast : (endMark marks : Int) = marks.getLastD 0 := Int.toNat_of_nonneg hp
  have hres : ((width - 2 * endMark marks : Nat) : Int) =
      (width : Int) - 2 * marks.getLastD 0 := by omega
  simp only [choices, Finset.mem_Icc, Nat.zero_le, true_and, le_min_iff]
  constructor
  · rintro ⟨i, ⟨hi, hd⟩, rfl⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨hx, hi, hd⟩
    refine ⟨(x - marks.getLastD 0).toNat, ⟨by omega, by omega⟩, by omega⟩

private theorem extend_term (width d : Nat) (marks : List Int)
    (hb : 2 * endMark marks ≤ width) :
    term width marks * qInteger (d + 1) =
      ∑ ms ∈ extensions width d marks, term (width + d) ms := by
  have hdec := QIntegerProductDecomposition (width - 2 * endMark marks) d
  change qInteger (width - 2 * endMark marks + 1) * qInteger (d + 1) =
      ∑ i ∈ choices width d marks, (Polynomial.X : Polynomial Rat) ^ i *
        qInteger (width - 2 * endMark marks + d - 2 * i + 1) at hdec
  simp only [term] at *
  rw [mul_assoc, hdec, Finset.mul_sum, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  rw [appendMark_end, ← mul_assoc, ← pow_add]
  congr 2
  omega

private theorem extensions_disjoint {width d : Nat} {s : Finset (List Int)} {length : Nat}
    (hlen : ∀ m ∈ s, List.length m = length) :
    (↑s : Set (List Int)).PairwiseDisjoint (extensions width d) := by
  intro m hm n hn hmn
  change Disjoint (extensions width d m) (extensions width d n)
  rw [Finset.disjoint_left]
  intro ms hms hns
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hms
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hns
  have he := hi.trans hj.symm
  change m ++ [_] = n ++ [_] at he
  exact hmn (List.append_inj he ((hlen m hm).trans (hlen n hn).symm)).1

private theorem mem_extensions {labels : List Nat} {d : Nat} {s : Finset (List Int)}
    (hn : labels ≠ []) (hs : ∀ m, m ∈ s ↔ prefixOK labels m)
    (hb : ∀ m ∈ s, 0 ≤ m.getLastD 0 ∧ 2 * endMark m ≤ labels.sum)
    (ms : List Int) :
    ms ∈ s.biUnion (extensions labels.sum d) ↔ prefixOK (labels ++ [d]) ms := by
  constructor
  · intro h
    obtain ⟨m, hm, he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    have hgood := (hs m).mp hm
    have hmne : m ≠ [] := by
      intro he
      exact hn (List.length_eq_zero_iff.mp (hgood.1.symm.trans (congrArg List.length he)))
    change prefixOK (labels ++ [d]) (m ++ [Int.ofNat (endMark m + i)])
    refine (prefix_snoc hgood.1 hmne).mpr ⟨hgood, ?_⟩
    exact (mark_choice_iff (hb m hm).1 (hb m hm).2 _).mp ⟨i, hi, rfl⟩
  · intro h
    have hne : ms ≠ [] := by
      intro he
      have hh := h.2.1
      simp [he] at hh
    obtain ⟨m, x, rfl⟩ : ∃ m x, ms = m ++ [x] :=
      ⟨ms.dropLast, ms.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hlen := h.1
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
    have hmne : m ≠ [] := by
      intro he
      exact hn (List.length_eq_zero_iff.mp (hlen.symm.trans (congrArg List.length he)))
    obtain ⟨hgood, hx⟩ := (prefix_snoc hlen hmne).mp h
    have hm := (hs m).mpr hgood
    obtain ⟨i, hi, he⟩ := (mark_choice_iff (hb m hm).1 (hb m hm).2 x).mpr hx
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_map.mpr
      ⟨i, hi, by change m ++ [_] = m ++ [x]; rw [he]⟩⟩

private theorem ends_in_bounds {width d : Nat} {s : Finset (List Int)}
    (hb : ∀ m ∈ s, 0 ≤ m.getLastD 0 ∧ 2 * endMark m ≤ width) :
    ∀ ms ∈ s.biUnion (extensions width d),
      0 ≤ ms.getLastD 0 ∧ 2 * endMark ms ≤ width + d := by
  intro ms h
  obtain ⟨m, hm, he⟩ := Finset.mem_biUnion.mp h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
  have hk := (hb m hm).2
  have hi' : i ≤ width - 2 * endMark m ∧ i ≤ d :=
    le_min_iff.mp (Finset.mem_Icc.mp hi).2
  refine ⟨?_, ?_⟩
  · change 0 ≤ (m ++ [((endMark m + i : Nat) : Int)]).getLastD 0
    rw [List.getLastD_eq_getLast?, List.getLast?_append]
    exact Int.natCast_nonneg _
  · rw [appendMark_end]
    omega

-- Lemma 4.2 of Pak–Panova–Swanson inserts one q-integer at a time.
-- The base case of that proof is t = 1, so we assume a nonempty label list.
-- The finite disjoint union implements the induction for actual integer lists,
-- preserving both the ordered prefix and the interval of allowed increments.
private theorem product_expansion (labels : List Nat) (hn : labels ≠ []) :
    ∃ s : Finset (List Int),
      (∀ m, m ∈ s ↔ prefixOK labels m) ∧
      (∀ m ∈ s, 0 ≤ m.getLastD 0 ∧ 2 * endMark m ≤ labels.sum) ∧
      (labels.map (fun d => qInteger (d + 1))).prod =
        ∑ m ∈ s, term labels.sum m := by
  induction labels using List.reverseRecOn with
  | nil => exact (hn rfl).elim
  | append_singleton labels d ih =>
    by_cases hl : labels = []
    · subst labels
      refine ⟨{[0]}, ?_, ?_, ?_⟩
      · intro m
        cases m with
        | nil => simp [prefixOK]
        | cons x xs => simp [prefixOK, stepOK, and_comm]
      · intro m hm
        have he : m = [0] := Finset.mem_singleton.mp hm
        subst m
        simp [endMark]
      · simp [term, endMark]
    · obtain ⟨s, hs, hb, he⟩ := ih hl
      refine ⟨s.biUnion (extensions labels.sum d), mem_extensions hl hs hb, ?_, ?_⟩
      · simpa only [List.sum_append, List.sum_singleton] using ends_in_bounds (d := d) hb
      · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
          List.sum_append, List.sum_singleton, he, Finset.sum_mul, Finset.sum_biUnion
            (extensions_disjoint (fun m hm => ((hs m).mp hm).1))]
        exact Finset.sum_congr rfl (fun m hm => extend_term _ _ _ (hb m hm).2)


-- In Theorem 5's first-half range the upper endpoint of each interval
-- is strictly above the requested degree, so only interval starts count.
-- A geometric sum turns each interval directly into two monomials.
private theorem first_difference_term (width n : Nat) (marks : List Int)
    (hn : 2 * n ≤ width) (hk : 2 * endMark marks ≤ width) :
    AddMonoidAlgebra.coeff ((1 - Polynomial.X) * term width marks) n =
      if n = endMark marks then 1 else 0 := by
  let X : Polynomial Rat := Polynomial.X
  let k := endMark marks
  have hgeom : qInteger (width - 2 * k + 1) * (1 - X) =
      1 - X ^ (width - 2 * k + 1) := geom_sum_mul_neg _ _
  have hdiff : (1 - X) * term width marks = X ^ k - X ^ (width - k + 1) := by
    change (1 - X) * (X ^ k * qInteger (width - 2 * k + 1)) = _
    rw [mul_comm (1 - X), mul_assoc, hgeom, mul_sub, mul_one, ← pow_add]
    congr 2
    omega
  have hne : n ≠ width - k + 1 := by omega
  change AddMonoidAlgebra.coeff ((1 - X) * term width marks) n = _
  rw [hdiff, Polynomial.coeff_sub]
  change (Polynomial.X ^ k : Polynomial Rat).coeff n -
    (Polynomial.X ^ (width - k + 1) : Polynomial Rat).coeff n = _
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, ite_eq_right hne, sub_zero]

private theorem last_mark_eq {marks : List Int} {x : Int}
    (h : marks.head? = some 0) :
    marks.getLast? = some x ↔ marks.getLastD 0 = x := by
  have hne : marks ≠ [] := by
    intro he
    simp [he] at h
  rw [List.getLast?_eq_some_getLast hne, List.getLastD_eq_getLast?,
    List.getLast?_eq_some_getLast hne]
  simp

private theorem signed_difference (labels : List Nat) (degree : Int)
    (hne : labels ≠ []) (hhalf : 2 * degree ≤ (labels.sum : Int)) :
    ∃ markings : Finset (List Int),
      (∀ marks, marks ∈ markings ↔ prefixOK labels marks ∧ marks.getLast? = some degree) ∧
      (if degree < 0 then 0
       else AddMonoidAlgebra.coeff ((1 - Polynomial.X) *
        (labels.map (fun d => qInteger (d + 1))).prod) degree.toNat) =
        (markings.card : Rat) := by
  obtain ⟨s, hs, hb, hsum⟩ := product_expansion labels hne
  let markings := s.filter (fun m => m.getLast? = some degree)
  refine ⟨markings, fun m => (Finset.mem_filter.trans (and_congr_left' (hs m))), ?_⟩
  by_cases hneg : degree < 0
  · rw [ite_eq_left hneg]
    have hempty : markings = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro marks hm
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hm
      have hlast := (last_mark_eq ((hs marks).mp hm).2.1).mp he
      have hnonneg := (hb marks hm).1
      omega
    simp [hempty]
  · rw [ite_eq_right hneg, hsum, Finset.mul_sum]
    change AddMonoidAlgebra.coeff (∑ m ∈ s, (1 - Polynomial.X) * term labels.sum m)
      degree.toNat = _
    rw [Polynomial.finsetSum_coeff]
    have hhalf' : 2 * degree.toNat ≤ labels.sum := by omega
    have heq (marks : List Int) (hm : marks ∈ s) :
        degree.toNat = endMark marks ↔ marks.getLast? = some degree := by
      rw [last_mark_eq ((hs marks).mp hm).2.1]
      have hnonneg := (hb marks hm).1
      unfold endMark
      omega
    calc
      (∑ m ∈ s, ((1 - Polynomial.X) * term labels.sum m).coeff degree.toNat) =
          ∑ m ∈ s, if m.getLast? = some degree then (1 : Rat) else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        simp only [first_difference_term _ _ _ hhalf' (hb m hm).2, heq m hm]
      _ = (markings.card : Rat) := by
        rw [← Finset.sum_filter]
        simp [markings]

private abbrev Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
private abbrev Branch (label : Label) := Fin label.1
private abbrev Tree := WType Branch

private abbrev nodeRule (label : Label) (childTypes : Branch label → Nat → Nat → Prop)
    (n k : Nat) :=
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

private abbrev valid : Tree → Nat → Nat → Prop :=
  WType.elim (Nat → Nat → Prop) (fun node => nodeRule node.1 node.2)

private abbrev orderedLabels : Tree → List Nat :=
  WType.elim (List Nat) (fun node =>
    if node.1.1 = 0 then [node.1.2.1] else List.flatten (List.ofFn node.2))

private abbrev unorderedLabels : Tree → Multiset Nat :=
  WType.elim (Multiset Nat) (fun node =>
    if node.1.1 = 0 then {node.1.2.1}
    else ∑ i : Branch node.1, node.2 i)

-- This multiset comparison is the same fold calculation used in
-- MarkedKohTreePairs. It connects the ordered article labels to KohTreeExpansion.
private theorem flatten_multiset {n : Nat} (children : Fin n → List Nat) :
    (↑(List.ofFn children).flatten : Multiset Nat) =
      ∑ i : Fin n, (↑(children i) : Multiset Nat) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, ← Multiset.coe_add, Fin.sum_univ_succ, ih]

private theorem orderedLabels_multiset (tree : Tree) :
    (↑(orderedLabels tree) : Multiset Nat) = unorderedLabels tree := by
  induction tree with
  | mk label children ih =>
    simp only [orderedLabels, unorderedLabels, WType.elim]
    split
    · rfl
    · rw [flatten_multiset]
      exact Finset.sum_congr rfl (fun i _ => ih i)

private theorem orderedLabels_nonempty (tree : Tree) : orderedLabels tree ≠ [] := by
  induction tree with
  | mk label children ih =>
    simp only [orderedLabels, WType.elim]
    split
    · simp
    · rename_i harity
      intro h
      let i : Branch label := ⟨0, Nat.pos_of_ne_zero harity⟩
      exact ih i (List.flatten_eq_nil_iff.mp h _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

private theorem tree_shift {tree : Tree} {n k : Nat} (hk : 1 ≤ k)
    (hv : valid tree n k) :
    ∃ shift : Nat, 2 * shift + (orderedLabels tree).sum = n * k := by
  obtain ⟨trees, hmember, hshift, _⟩ := KohTreeExpansion n k hk
  obtain ⟨shift, he⟩ := hshift tree ((hmember tree).mpr hv)
  refine ⟨shift, ?_⟩
  change 2 * shift + (unorderedLabels tree).sum = n * k at he
  rw [← orderedLabels_multiset, Multiset.sum_coe] at he
  exact he

private theorem pair_shift {a b : Nat} (ha : 4 ≤ a) (hb : 4 ≤ b)
    {first second : Tree} (hf : valid first (b - 3) 2) (hs : valid second (a - 2) b) :
    ∃ shift : Nat,
      2 * Int.ofNat shift + Int.ofNat ((orderedLabels first ++ orderedLabels second).sum) =
        Int.ofNat (a * b) - 6 := by
  obtain ⟨u, hu⟩ := tree_shift (by omega) hf
  obtain ⟨v, hv⟩ := tree_shift (by omega) hs
  have hu' : 2 * (u : Int) + ((orderedLabels first).sum : Int) =
      ((b - 3 : Nat) : Int) * 2 := by exact_mod_cast hu
  have hv' : 2 * (v : Int) + ((orderedLabels second).sum : Int) =
      ((a - 2 : Nat) : Int) * (b : Int) := by exact_mod_cast hv
  have hb' : ((b - 3 : Nat) : Int) = (b : Int) - 3 := by omega
  have ha' : ((a - 2 : Nat) : Int) = (a : Int) - 2 := by omega
  rw [hb'] at hu'
  rw [ha'] at hv'
  refine ⟨u + v, ?_⟩
  change 2 * ((u + v : Nat) : Int) +
    (↑(orderedLabels first ++ orderedLabels second).sum : Int) = (↑(a * b : Nat) : Int) - 6
  rw [List.sum_append]
  simp only [Int.natCast_add, Int.natCast_mul]
  linarith

private abbrev admissible (labels : List Nat) (marks : List Int) (D t : Int) :=
  marks.length = labels.length ∧ marks.head? = some 0 ∧
    (∃ shift : Nat, 2 * Int.ofNat shift + Int.ofNat labels.sum = D ∧
      marks.getLast? = some (t - Int.ofNat shift)) ∧ stepOK labels marks

private theorem admissible_iff {labels : List Nat} {marks : List Int} {D t : Int}
    {shift : Nat} (hshift : 2 * Int.ofNat shift + Int.ofNat labels.sum = D) :
    admissible labels marks D t ↔
      prefixOK labels marks ∧ marks.getLast? = some (t - Int.ofNat shift) := by
  constructor
  · rintro ⟨hlen, hhead, ⟨other, hother, hlast⟩, hstep⟩
    change 2 * (shift : Int) + (labels.sum : Int) = D at hshift
    change 2 * (other : Int) + (labels.sum : Int) = D at hother
    have he : other = shift := by omega
    subst other
    exact ⟨⟨hlen, hhead, hstep⟩, hlast⟩
  · rintro ⟨⟨hlen, hhead, hstep⟩, hlast⟩
    exact ⟨hlen, hhead, ⟨shift, hshift, hlast⟩, hstep⟩

private theorem finite_fiber {a b r : Nat}
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hr : 2 ≤ r) (hab : 2 * r + 2 ≤ a * b)
    {first second : Tree} (hf : valid first (b - 3) 2) (hs : valid second (a - 2) b) :
    ∃ markings : Finset (List Int), ∀ marks,
      marks ∈ markings ↔ admissible (orderedLabels first ++ orderedLabels second)
        marks (Int.ofNat (a * b) - 6) (Int.ofNat r - 2) := by
  classical
  obtain ⟨pairs, hpair⟩ := MarkedKohTreePairs a b r ha hb hr hab
  refine ⟨(pairs.filter (fun p => p.1 = first ∧ p.2.1 = second)).image (fun p => p.2.2), ?_⟩
  intro marks
  constructor
  · intro h
    obtain ⟨⟨f, s, m⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hm, he1, he2⟩ := Finset.mem_filter.mp hp
    change f = first at he1
    change s = second at he2
    change m = marks at he
    subst f s m
    exact ((hpair first second marks).mp hm).2.2
  · intro h
    exact Finset.mem_image.mpr ⟨(first, second, marks),
      Finset.mem_filter.mpr ⟨(hpair first second marks).mpr ⟨hf, hs, h⟩, rfl, rfl⟩, rfl⟩

end QIntegerProductMarkingProof

open QIntegerProductMarkingProof

theorem QIntegerProductMarkingIdentity : (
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
let qInteger : Nat → Polynomial Rat :=
  fun s => Finset.sum (Finset.range s) (fun j => (Polynomial.X : Polynomial Rat) ^ j)
∀ a b r : Nat, 4 ≤ a → 4 ≤ b → 2 ≤ r → 2 * r + 2 ≤ a * b →
  ∀ first second : Tree,
    isKohTree first (b - 3) 2 → isKohTree second (a - 2) b →
    let labels := leafLabels first ++ leafLabels second
    let D := Int.ofNat (a * b) - 6
    let t := Int.ofNat r - 2
    let product := List.prod (List.map (fun d => qInteger (d + 1)) labels)
    ∃ shift : Nat, 2 * Int.ofNat shift + Int.ofNat (List.sum labels) = D ∧
      ∃ markings : Finset (List Int),
        (∀ marks : List Int, marks ∈ markings ↔ admissible labels marks D t) ∧
        (let degree := t - Int.ofNat shift
         if degree < 0 then 0
         else AddMonoidAlgebra.coeff ((1 - Polynomial.X) * product) (Int.toNat degree))
          = (Finset.card markings : Rat)
) :=
(by
  intro _ _ _ _ _ _ _ _ a b r ha hb hr hab first second hf hs
  let labels := orderedLabels first ++ orderedLabels second
  let D : Int := Int.ofNat (a * b) - 6
  let t : Int := Int.ofNat r - 2
  change ∃ shift : Nat, 2 * Int.ofNat shift + Int.ofNat labels.sum = D ∧
    ∃ markings : Finset (List Int),
      (∀ marks, marks ∈ markings ↔ admissible labels marks D t) ∧
      (let degree := t - Int.ofNat shift
       if degree < 0 then 0
       else AddMonoidAlgebra.coeff ((1 - Polynomial.X) *
         (labels.map (fun d => qInteger (d + 1))).prod) degree.toNat) = (markings.card : Rat)
  -- Theorem 5, first step: the two KOH shifts from Proposition 3.4 add.
  obtain ⟨shift, hshift⟩ := pair_shift ha hb hf hs
  have hnonempty : labels ≠ [] := by
    intro h
    exact orderedLabels_nonempty first (List.append_eq_nil_iff.mp h).1
  -- Theorem 5, coefficient step: use Lemma 4.2 on the concatenated list.
  -- The signed degree is kept until the negative case has been discharged.
  have hhalf : 2 * (t - Int.ofNat shift) ≤ (labels.sum : Int) := by
    have hbound : 2 * (r : Int) + 2 ≤ ((a * b : Nat) : Int) := by exact_mod_cast hab
    change 2 * (shift : Int) + (labels.sum : Int) = ((a * b : Nat) : Int) - 6 at hshift
    change 2 * ((r : Int) - 2 - (shift : Int)) ≤ (labels.sum : Int)
    omega
  obtain ⟨counted, hcounted, hcoeff⟩ :=
    signed_difference labels (t - Int.ofNat shift) hnonempty hhalf
  -- Compare the local enumeration with the registered finite pair fibre.
  obtain ⟨markings, hmarkings⟩ := finite_fiber ha hb hr hab hf hs
  refine ⟨shift, hshift, markings, hmarkings, ?_⟩
  have heq : counted = markings := by
    ext marks
    exact (hcounted marks).trans
      ((admissible_iff hshift).symm.trans (hmarkings marks).symm)
  rwa [heq] at hcoeff)

#print axioms QIntegerProductMarkingIdentity
