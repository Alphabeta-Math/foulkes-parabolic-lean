private def keep {α : Type*} (grade : α → ℕ) (k : ℕ) (s : Multiset α) : Multiset α :=
  s.filter (fun x => grade x = k)

-- Lemma 2, the weight-two step. The auxiliary weight-zero and weight-one
-- cases are needed for induction on the multiset. Keeping multiplicities
-- in the filters distinguishes a single grade-two entry from two grade-one entries.
private theorem classify {α : Type*} (grade : α → ℕ) (s : Multiset α) :
    (weight grade s = 0 ↔ (keep grade 0 s).card = s.card) ∧
    (weight grade s = 1 ↔ (keep grade 1 s).card = 1 ∧ (keep grade 0 s).card + 1 = s.card) ∧
    (weight grade s = 2 ↔
      ((keep grade 2 s).card = 1 ∧ (keep grade 0 s).card + 1 = s.card) ∨
      ((keep grade 1 s).card = 2 ∧ (keep grade 0 s).card + 2 = s.card)) := by
  induction s using Multiset.induction_on with
  | empty => simp [weight, keep]
  | @cons x s ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hb : (keep grade 0 s).card + (keep grade 1 s).card + (keep grade 2 s).card ≤ s.card := by
      have split := congrArg Multiset.card (Multiset.filter_add_not (fun x => grade x = 0) s)
      have split' := congrArg Multiset.card
        (Multiset.filter_add_not (fun x => grade x = 1) (s.filter (fun x => grade x ≠ 0)))
      rw [Multiset.card_add] at split split'
      have hfirst : (s.filter (fun x => grade x ≠ 0)).filter (fun x => grade x = 1) =
          keep grade 1 s := by
        unfold keep
        rw [Multiset.filter_filter]
        exact Multiset.filter_congr (fun x _ => by omega)
      rw [hfirst] at split'
      have hsecond : keep grade 2 s ≤
          (s.filter (fun x => grade x ≠ 0)).filter (fun x => grade x ≠ 1) := by
        unfold keep
        rw [Multiset.filter_filter]
        exact Multiset.monotone_filter_right s (fun x hx => by omega)
      have := Multiset.card_le_card hsecond
      change (keep grade 0 s).card + (s.filter (fun x => grade x ≠ 0)).card = s.card at split
      change _ + ((s.filter (fun x => grade x ≠ 0)).filter (fun x => grade x ≠ 1)).card =
        (s.filter (fun x => grade x ≠ 0)).card at split'
      omega
    have hcons : weight grade (x ::ₘ s) = grade x + weight grade s := by simp [weight]
    rw [hcons]
    simp only [keep, Multiset.filter_cons, Multiset.card_cons] at h0 h1 h2 hb ⊢
    by_cases hz : grade x = 0
    · simp [hz]
      omega
    by_cases ho : grade x = 1
    · simp only [ho, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide,
        eq_self, ite_true, ite_false, Multiset.card_add, Multiset.card_zero, Multiset.card_singleton]
      omega
    by_cases ht : grade x = 2
    · simp only [ht, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        eq_self, ite_true, ite_false, Multiset.card_add, Multiset.card_zero, Multiset.card_singleton]
      omega
    · simp [hz, ho, ht]
      omega

private abbrev Graded {α : Type*} (grade : α → ℕ) (k : ℕ) := {x : α // grade x = k}

private def view {α : Type*} (grade : α → ℕ) (k : ℕ) (s : Multiset α)
    {r : ℕ} (hr : (keep grade k s).card = r) : Sym (Graded grade k) r :=
  ⟨(keep grade k s).pmap Subtype.mk (fun _ hx => (Multiset.mem_filter.mp hx).2),
    by simpa only [Multiset.card_pmap] using hr⟩

private theorem view_map {α : Type*} (grade : α → ℕ) (k : ℕ) (s : Multiset α)
    {r : ℕ} (hr : (keep grade k s).card = r) :
    ((view grade k s hr).toMultiset.map Subtype.val) = keep grade k s :=
  map_pmap_forget _ _ _ _ (fun _ _ => rfl)

private theorem keep_graded {α : Type*} (grade : α → ℕ) {k l : ℕ}
    (s : Multiset (Graded grade l)) :
    keep grade k (s.map Subtype.val) = if l = k then s.map Subtype.val else 0 := by
  classical
  unfold keep
  by_cases h : l = k
  · rw [ite_eq_left h]
    exact Multiset.filter_eq_self.mpr fun x hx => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
      exact y.property.trans h
  · rw [ite_eq_right h]
    exact Multiset.filter_eq_nil.mpr fun x hx hgrade => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
      exact h (y.property.symm.trans hgrade)

private abbrev Pattern {α : Type*} (grade : α → ℕ) (b k r : ℕ) :=
  {s : Sym α b // (keep grade k s.toMultiset).card = r ∧
    (keep grade 0 s.toMultiset).card = b - r}

private theorem pattern_split {α : Type*} {grade : α → ℕ} {b k r : ℕ}
    (hk : k ≠ 0) (hr : r ≤ b) (s : Pattern grade b k r) :
    keep grade k (Sym.toMultiset s.1) + keep grade 0 (Sym.toMultiset s.1) =
      Sym.toMultiset s.1 := by
  let xs := Sym.toMultiset s.1
  have hsub : keep grade 0 xs ≤ xs.filter (fun x => grade x ≠ k) :=
    Multiset.monotone_filter_right xs (fun x h hx => hk (hx.symm.trans h))
  have hle : keep grade k xs + keep grade 0 xs ≤ xs := by
    calc
      _ ≤ keep grade k xs + xs.filter (fun x => grade x ≠ k) := add_le_add_right hsub _
      _ = xs := Multiset.filter_add_not _ _
  apply Multiset.eq_of_le_of_card_le hle
  rw [Multiset.card_add, s.property.1, s.property.2, Sym.card_coe, Nat.add_sub_of_le hr]

private def merge {α : Type*} (grade : α → ℕ) {b k r : ℕ}
    (hk : k ≠ 0) (hr : r ≤ b)
    (p : Sym (Graded grade k) r × Sym (Graded grade 0) (b - r)) :
    Pattern grade b k r := by
  let xs := p.1.toMultiset.map Subtype.val + p.2.toMultiset.map Subtype.val
  have hcard : xs.card = b := by
    simp only [xs, Multiset.card_add, Multiset.card_map, Sym.card_coe]
    exact Nat.add_sub_of_le hr
  refine ⟨⟨xs, hcard⟩, ?_⟩
  change (keep grade k xs).card = r ∧ (keep grade 0 xs).card = b - r
  have hadd (l : ℕ) : keep grade l xs =
    keep grade l (p.1.toMultiset.map Subtype.val) +
      keep grade l (p.2.toMultiset.map Subtype.val) := Multiset.filter_add _ _ _
  simp [hadd, keep_graded, hk, Ne.symm hk, Multiset.card_map]

private def splitEquiv {α : Type*} (grade : α → ℕ) {b k r : ℕ}
    (hk : k ≠ 0) (hr : r ≤ b) :
    (Sym (Graded grade k) r × Sym (Graded grade 0) (b - r)) ≃ Pattern grade b k r where
  toFun := merge grade hk hr
  invFun s := ⟨view grade k (Sym.toMultiset s.1) s.property.1,
    view grade 0 (Sym.toMultiset s.1) s.property.2⟩
  left_inv p := by
    ext1
    · apply Sym.ext
      apply Multiset.map_injective Subtype.val_injective
      rw [view_map]
      change keep grade k
          (p.1.toMultiset.map Subtype.val + p.2.toMultiset.map Subtype.val) =
        p.1.toMultiset.map Subtype.val
      have ha : keep grade k
          (p.1.toMultiset.map Subtype.val + p.2.toMultiset.map Subtype.val) =
        keep grade k (p.1.toMultiset.map Subtype.val) +
          keep grade k (p.2.toMultiset.map Subtype.val) := Multiset.filter_add _ _ _
      simp [ha, keep_graded, Ne.symm hk]
    · apply Sym.ext
      apply Multiset.map_injective Subtype.val_injective
      rw [view_map]
      change keep grade 0
          (p.1.toMultiset.map Subtype.val + p.2.toMultiset.map Subtype.val) =
        p.2.toMultiset.map Subtype.val
      have ha : keep grade 0
          (p.1.toMultiset.map Subtype.val + p.2.toMultiset.map Subtype.val) =
        keep grade 0 (p.1.toMultiset.map Subtype.val) +
          keep grade 0 (p.2.toMultiset.map Subtype.val) := Multiset.filter_add _ _ _
      simp [ha, keep_graded, hk]
  right_inv s := by
    apply Subtype.ext
    apply Sym.ext
    change (view grade k (Sym.toMultiset s.1) s.property.1).toMultiset.map Subtype.val +
      (view grade 0 (Sym.toMultiset s.1) s.property.2).toMultiset.map Subtype.val =
        Sym.toMultiset s.1
    rw [view_map, view_map]
    exact pattern_split hk hr s

private theorem pattern_weight {α : Type*} [Fintype α] [DecidableEq α]
    (grade f : α → ℕ) {b k r : ℕ} (hk : k ≠ 0) (hr : r ≤ b) :
    (∑ s : Pattern grade b k r, q ^ weight f (Sym.toMultiset s.1)) =
      (∑ u : Sym (Graded grade k) r, q ^ weight (f ∘ Subtype.val) u.toMultiset) *
      (∑ v : Sym (Graded grade 0) (b - r), q ^ weight (f ∘ Subtype.val) v.toMultiset) := by
  classical
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun p : Sym (Graded grade k) r × Sym (Graded grade 0) (b - r) =>
    q ^ weight (f ∘ Subtype.val) p.1.toMultiset *
      q ^ weight (f ∘ Subtype.val) p.2.toMultiset)]
  refine Fintype.sum_equiv (splitEquiv grade hk hr).symm _ _ ?_
  intro s
  change q ^ weight f (Sym.toMultiset s.1) =
    q ^ weight (f ∘ Subtype.val)
      (view grade k (Sym.toMultiset s.1) s.property.1).toMultiset *
    q ^ weight (f ∘ Subtype.val)
      (view grade 0 (Sym.toMultiset s.1) s.property.2).toMultiset
  simp only [← pow_add, weight, ← Multiset.map_map, view_map]
  rw [← Multiset.sum_add, ← Multiset.map_add, pattern_split hk hr s]
