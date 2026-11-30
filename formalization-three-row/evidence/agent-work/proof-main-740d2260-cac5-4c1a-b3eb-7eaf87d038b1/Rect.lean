namespace GaussianRectangleProof
open Multiset

private def rect (b a n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.restricted n (· ≤ a)).filter (fun p => p.parts.card ≤ b)

private theorem mem_rect {b a n : ℕ} {p : Nat.Partition n} :
    p ∈ rect b a n ↔ p.parts.card ≤ b ∧ ∀ i ∈ p.parts, i ≤ a := by
  simp [rect, Nat.Partition.restricted, and_comm]

/-
Section 1 states the rectangle enumeration used in Lemma 2 for third
weight zero and in Corollary 6 for weak pairs. We keep the coordinator's
zero-padding argument in the multiset representation of partitions.
A partition of length at most b has a zero in b+1 slots. Removing that
zero is the identity on the underlying positive parts. A partition of
length b+1 loses one from each slot and ofSums erases the residual zeros.

Equal entries retain their multiplicity. In the inspected 18 March 2020
Dörfler–Ikenmeyer–Panova NSF preprint, Proposition 4.5 (p. 10) uses [a]_q
for two copies of a third-weight-one monomial. A repeated middle exponent
j has sum j+j, giving [a]_(q²). As Section 5 reports, at a=b=4 and
λ=(11,3,2) the six weight counts give 14−10−9+5+4−3=1, while the
preprint's Proposition 4.8 (p. 12) gives 3. The multiset counts here have
the convention used in the repaired Lemma 2.
-/
private theorem sum_succ (s : Multiset ℕ) :
    (s.map Nat.succ).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    simp only [map_cons, sum_cons, ih, card_cons, Nat.succ_eq_add_one]
    omega

private theorem succ_pred_parts {n : ℕ} (p : Nat.Partition n) :
    (p.parts.map Nat.pred).map Nat.succ = p.parts := by
  have h : p.parts.map (Nat.succ ∘ Nat.pred) = p.parts.map id :=
    Multiset.map_congr rfl fun i hi => Nat.succ_pred_eq_of_pos (p.parts_pos hi)
  simpa only [Multiset.map_map, Multiset.map_id] using h

private theorem card_le_size {n : ℕ} (p : Nat.Partition n) : p.parts.card ≤ n := by
  have h := congrArg Multiset.sum (succ_pred_parts p)
  rw [sum_succ, card_map, p.parts_sum] at h
  omega

private def lower {b n : ℕ} (p : Nat.Partition n) (hp : p.parts.card = b) :
    Nat.Partition (n - b) :=
  Nat.Partition.ofSums _ (p.parts.map Nat.pred) (by
    have h := congrArg Multiset.sum (succ_pred_parts p)
    rw [sum_succ, card_map, hp, p.parts_sum] at h
    omega)

private def pad {n : ℕ} (b : ℕ) (p : Nat.Partition n) : Multiset ℕ :=
  p.parts + replicate (b - p.parts.card) 0

private theorem card_pad {b n : ℕ} (p : Nat.Partition n) (hp : p.parts.card ≤ b) :
    (pad b p).card = b := by
  simpa [pad] using Nat.add_sub_of_le hp

private def raise {b n : ℕ} (hn : b ≤ n) (p : Nat.Partition (n - b))
    (hp : p.parts.card ≤ b) : Nat.Partition n where
  parts := (pad b p).map Nat.succ
  parts_pos := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hi
    exact Nat.succ_pos j
  parts_sum := by
    rw [sum_succ, card_pad p hp]
    simp [pad, p.parts_sum, Nat.sub_add_cancel hn]

private theorem lower_mem {b a n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ rect b (a + 1) n) (hc : p.parts.card = b) :
    lower p hc ∈ rect b a (n - b) := by
  rw [mem_rect] at hp ⊢
  change ((p.parts.map Nat.pred).filter (· ≠ 0)).card ≤ b ∧
    ∀ i ∈ (p.parts.map Nat.pred).filter (· ≠ 0), i ≤ a
  constructor
  · exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [hc])
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_filter.mp hi).1
    apply Nat.le_of_succ_le_succ
    rw [Nat.succ_pred_eq_of_pos (p.parts_pos hj)]
    exact hp.2 j hj

private theorem raise_mem {b a n : ℕ} (hn : b ≤ n) {p : Nat.Partition (n - b)}
    (hp : p ∈ rect b a (n - b)) :
    raise hn p (mem_rect.mp hp).1 ∈
      (rect b (a + 1) n).filter (fun p => p.parts.card = b) := by
  have hc := card_pad p (mem_rect.mp hp).1
  refine Finset.mem_filter.mpr ⟨mem_rect.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa [raise] using hc.le
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
    rcases Multiset.mem_add.mp hj with hj | hj
    · exact Nat.succ_le_succ ((mem_rect.mp hp).2 j hj)
    · have hzero := Multiset.eq_of_mem_replicate hj
      omega
  · simpa [raise] using hc

private theorem pad_lower {b n : ℕ} (p : Nat.Partition n) (hc : p.parts.card = b) :
    pad b (lower p hc) = p.parts.map Nat.pred := by
  let s := p.parts.map Nat.pred
  change s.filter (· ≠ 0) + replicate (b - (s.filter (· ≠ 0)).card) 0 = s
  have hs : s.card = b := by simp [s, hc]
  have hsplit := Multiset.filter_add_not (· ≠ (0 : ℕ)) s
  have hzero : s.filter (fun i => ¬ i ≠ 0) =
      replicate (s.filter (fun i => ¬ i ≠ 0)).card 0 := by
    apply Multiset.eq_replicate_card.mpr
    intro i hi
    exact not_not.mp (Multiset.mem_filter.mp hi).2
  have hcard := congrArg Multiset.card hsplit
  rw [Multiset.card_add, hs] at hcard
  have hcount : b - (s.filter (· ≠ 0)).card =
      (s.filter (fun i => ¬ i ≠ 0)).card := by omega
  rw [hcount, ← hzero, hsplit]

private theorem lower_raise {b n : ℕ} (hn : b ≤ n) (p : Nat.Partition (n - b))
    (hp : p.parts.card ≤ b) (hc : (raise hn p hp).parts.card = b) :
    lower (raise hn p hp) hc = p := by
  apply Nat.Partition.ext
  change (((pad b p).map Nat.succ).map Nat.pred).filter (· ≠ 0) = p.parts
  rw [Multiset.map_map]
  change ((pad b p).map id).filter (· ≠ 0) = p.parts
  rw [Multiset.map_id, pad, Multiset.filter_add]
  have hparts : p.parts.filter (· ≠ 0) = p.parts :=
    Multiset.filter_eq_self.mpr fun _ hi => (p.parts_pos hi).ne'
  have hzeros : (replicate (b - p.parts.card) (0 : ℕ)).filter (· ≠ 0) = 0 := by
    exact Multiset.filter_eq_nil.mpr fun _ hi hne => hne (Multiset.eq_of_mem_replicate hi)
  rw [hparts, hzeros, add_zero]

private theorem card_full {b a n : ℕ} (hn : b ≤ n) :
    ((rect b (a + 1) n).filter (fun p => p.parts.card = b)).card =
      (rect b a (n - b)).card := by
  refine Finset.card_bij'
    (fun p hp => lower p (Finset.mem_filter.mp hp).2)
    (fun p hp => raise hn p (mem_rect.mp hp).1) ?_ ?_ ?_ ?_
  · intro p hp
    exact lower_mem (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  · intro p hp
    exact raise_mem hn hp
  · intro p hp
    apply Nat.Partition.ext
    change (pad b (lower p (Finset.mem_filter.mp hp).2)).map Nat.succ = p.parts
    rw [pad_lower, succ_pred_parts]
  · intro p hp
    exact lower_raise hn p (mem_rect.mp hp).1 _

private theorem card_rect_succ (b a n : ℕ) :
    (rect (b + 1) (a + 1) n).card = (rect b (a + 1) n).card +
      if b + 1 ≤ n then (rect (b + 1) a (n - (b + 1))).card else 0 := by
  let s := rect (b + 1) (a + 1) n
  have hshort : s.filter (fun p => p.parts.card ≤ b) = rect b (a + 1) n := by
    ext p
    simp only [s, Finset.mem_filter, mem_rect]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (Nat.le_succ b), h.2⟩, h.1⟩⟩
  have hfull : s.filter (fun p => ¬ p.parts.card ≤ b) =
      s.filter (fun p => p.parts.card = b + 1) := by
    ext p
    simp only [s, Finset.mem_filter, mem_rect]
    constructor
    · intro ⟨h, hnb⟩
      refine ⟨h, ?_⟩
      have := h.1
      omega
    · intro ⟨h, he⟩
      exact ⟨h, by omega⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := s)
    (fun p : Nat.Partition n => p.parts.card ≤ b)
  rw [hshort, hfull] at hsplit
  change s.card = _
  rw [← hsplit]
  by_cases hn : b + 1 ≤ n
  · rw [ite_eq_left hn, card_full hn]
  · have hempty : (s.filter (fun p => p.parts.card = b + 1)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have he := (Finset.mem_filter.mp hp).2
      have hle := card_le_size p
      omega
    rw [ite_eq_right hn, hempty, Finset.card_empty]

private theorem card_rect_thin (b a n : ℕ) (h : b = 0 ∨ a = 0) :
    (rect b a n).card = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_left rfl]
    have he : rect b a 0 = {Nat.Partition.indiscrete 0} := by
      ext p
      simp [mem_rect, Subsingleton.elim p (Nat.Partition.indiscrete 0)]
    rw [he, Finset.card_singleton]
  · rw [ite_eq_right hn]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hempty : p.parts = 0 := by
      rcases h with rfl | rfl
      · exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_rect.mp hp).1)
      · apply Multiset.eq_zero_of_forall_notMem
        intro i hi
        exact (p.parts_pos hi).not_ge ((mem_rect.mp hp).2 i hi)
    exact hn (by simpa [hempty] using p.parts_sum.symm)

end GaussianRectangleProof
