private abbrev Triple (a : ℕ) := {t : Fin 3 → Fin (a + 1) //
  ∑ i, (t i).val = a}

private def second {a : ℕ} (t : Triple a) : ℕ := (t.val 1).val
private def third {a : ℕ} (t : Triple a) : ℕ := (t.val 2).val

private theorem triple_sum {a : ℕ} (t : Triple a) :
    (t.val 0).val + second t + third t = a := by
  simpa only [Fin.sum_univ_three, second, third] using t.property

private def tripleAt (a k : ℕ) (hk : k ≤ a) (j : Fin (a - k + 1)) :
    Graded (@third a) k := by
  have hj := j.isLt
  let x : Fin (a + 1) := ⟨a - (j.val + k), by omega⟩
  let y : Fin (a + 1) := ⟨j.val, by omega⟩
  let z : Fin (a + 1) := ⟨k, by omega⟩
  let t : Fin 3 → Fin (a + 1) := ![x, y, z]
  have hs : ∑ i, (t i).val = a := by
    rw [Fin.sum_univ_three]
    change a - (j.val + k) + j.val + k = a
    omega
  exact ⟨⟨t, hs⟩, rfl⟩

-- The article's explicit triple (a-j-k,j,k) gives the inverse on each slice.
private def slice (a k : ℕ) (hk : k ≤ a) :
    Graded (@third a) k ≃ Fin (a - k + 1) where
  toFun t := ⟨second t.val, by
    have hs := triple_sum t.val
    have hg := t.property
    change third t.val = k at hg
    omega⟩
  invFun := tripleAt a k hk
  left_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hs := triple_sum t.val
    have hg := t.property
    change third t.val = k at hg
    fin_cases i
    · change a - (second t.val + k) = (t.val.val 0).val
      omega
    · rfl
    · exact hg.symm
  right_inv j := Fin.ext rfl

private theorem slice_weight (a k : ℕ) (hk : k ≤ a) (n : ℕ) :
    (∑ s : Sym (Graded (@third a) k) n, q ^ weight (second ∘ Subtype.val) s.toMultiset) =
      ∑ s : Sym (Fin (a - k + 1)) n, q ^ weight Fin.val s.toMultiset := by
  refine Fintype.sum_equiv (Sym.equivCongr (slice a k hk)) _ _ ?_
  intro s
  rw [Sym.equivCongr_apply, Sym.coe_map]
  simp only [weight, Multiset.map_map]
  rfl

private theorem weight_cast {α : Type*} (f : α → ℕ) (s : Multiset α) :
    (s.map (fun x => Int.ofNat (f x))).sum = (weight f s : ℤ) := by
  change (s.map ((Nat.castAddMonoidHom ℤ) ∘ f)).sum = _
  rw [← Multiset.map_map, Multiset.sum_hom]
  rfl

private def coordinate (a n : ℕ) (i : Fin 3) (s : Sym (Triple a) n) : ℤ :=
  (s.toMultiset.map (fun t => Int.ofNat (t.val i).val)).sum

private def term (a n : ℕ) (s : Sym (Triple a) n) : Polynomial ℚ :=
  q ^ (coordinate a n 1 s).toNat

private theorem term_eq (a n : ℕ) (s : Sym (Triple a) n) :
    term a n s = q ^ weight second s.toMultiset := by
  change q ^ ((s.toMultiset.map (fun t => Int.ofNat (second t))).sum).toNat = _
  rw [weight_cast, Int.toNat_natCast]

private theorem coordinate_third (a n : ℕ) (s : Sym (Triple a) n) :
    coordinate a n 2 s = (weight third s.toMultiset : ℤ) := weight_cast _ _

private abbrev hasPattern (a b k r : ℕ) (s : Sym (Triple a) b) : Prop :=
  (keep third k s.toMultiset).card = r ∧ (keep third 0 s.toMultiset).card = b - r

private theorem classify_two (a b : ℕ) (hb : 4 ≤ b) (s : Sym (Triple a) b) :
    coordinate a b 2 s = 2 ↔ hasPattern a b 2 1 s ∨ hasPattern a b 1 2 s := by
  have h := (classify third s.toMultiset).2.2
  rw [Sym.card_coe] at h
  have hcard : weight third s.toMultiset = 2 ↔ coordinate a b 2 s = 2 := by
    rw [coordinate_third]
    omega
  rw [← hcard]
  unfold hasPattern
  omega

private theorem all_zero {α : Type*} (grade : α → ℕ) (s : Multiset α) :
    weight grade s = 0 ↔ ∀ x ∈ s, grade x = 0 := by
  unfold weight
  constructor
  · intro h x hx
    exact Multiset.sum_eq_zero_iff.mp h _ (Multiset.mem_map_of_mem _ hx)
  · intro h
    apply Multiset.sum_eq_zero
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hj
    exact h x hx

private def zeroEquiv (a n : ℕ) :
    Sym (Graded (@third a) 0) n ≃ {s : Sym (Triple a) n // coordinate a n 2 s = 0} where
  toFun s := ⟨s.map Subtype.val, by
    rw [coordinate_third, Nat.cast_eq_zero, all_zero, Sym.coe_map]
    intro x hx
    obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp hx
    exact t.property⟩
  invFun s := view third 0 (Sym.toMultiset s.1) (by
    have hs := s.property
    rw [coordinate_third, Nat.cast_eq_zero] at hs
    have hk : keep third 0 (Sym.toMultiset s.1) = Sym.toMultiset s.1 :=
      Multiset.filter_eq_self.mpr ((all_zero _ _).mp hs)
    rw [hk, Sym.card_coe])
  left_inv s := by
    apply Sym.ext
    apply Multiset.map_injective Subtype.val_injective
    rw [view_map, Sym.coe_map, keep_graded]
    simp
  right_inv s := by
    have hs := s.property
    rw [coordinate_third, Nat.cast_eq_zero] at hs
    apply Subtype.ext
    apply Sym.ext
    rw [Sym.coe_map, view_map]
    exact Multiset.filter_eq_self.mpr ((all_zero _ _).mp hs)

private theorem zero_weight_sum (a n : ℕ) :
    ∑ s ∈ Finset.univ.filter (fun s : Sym (Triple a) n => coordinate a n 2 s = 0),
      term a n s = gaussian (a + n) n := by
  classical
  rw [Finset.sum_subtype (p := fun s => coordinate a n 2 s = 0) _ (fun _ => by simp),
    ← rectangle n a]
  have hs := slice_weight a 0 (Nat.zero_le a) n
  rw [Nat.sub_zero] at hs
  rw [← hs]
  symm
  refine Fintype.sum_equiv (zeroEquiv a n) _ _ ?_
  intro s
  rw [term_eq]
  change q ^ weight (second ∘ Subtype.val) s.toMultiset =
    q ^ weight second (s.toMultiset.map Subtype.val)
  simp [weight, Multiset.map_map]

private def pairSet (a : ℕ) : Finset (Fin a × Fin a) :=
  Finset.univ.filter (fun p => p.1 ≤ p.2)

private def pairTerm {a : ℕ} (p : Fin a × Fin a) : Polynomial ℚ :=
  q ^ (p.1.val + p.2.val)

private def pairPoly (a : ℕ) : Polynomial ℚ := ∑ p ∈ pairSet a, pairTerm p

private theorem pair_sym_sum (a : ℕ) :
    pairPoly a = ∑ s : Sym (Fin a) 2, q ^ weight Fin.val s.toMultiset := by
  classical
  unfold pairPoly
  rw [Finset.sum_subtype (p := fun p : Fin a × Fin a => p.1 ≤ p.2) _ (fun _ => by simp [pairSet])]
  refine Fintype.sum_equiv orderedPairSym _ _ ?_
  intro p
  change pairTerm p.val = q ^ weight Fin.val ({p.val.1, p.val.2} : Multiset (Fin a))
  simp [weight, pairTerm]

-- Lemma 2 keeps the diagonal of the weak pair. A two-element multiset
-- determines its lower entry, and removing one copy determines its upper entry.
private theorem unique_pair (a b : ℕ) (ha : 4 ≤ a) (s : Sym (Triple a) b)
    (hs : hasPattern a b 1 2 s) :
    ∃! p : Fin a × Fin a, p ∈ pairSet a ∧
      (keep third 1 s.toMultiset).map second = Multiset.ofList [p.1.val, p.2.val] := by
  have h1 : 1 ≤ a := by omega
  let e : Graded (@third a) 1 ≃ Fin a :=
    (slice a 1 h1).trans (finCongr (by omega))
  let u : Sym (Graded (@third a) 1) 2 := view third 1 s.toMultiset hs.1
  let v := u.map e
  let p := orderedPairSym.symm v
  have hmaps : (keep third 1 s.toMultiset).map second = v.toMultiset.map Fin.val := by
    rw [← view_map third 1 s.toMultiset hs.1]
    change (u.toMultiset.map Subtype.val).map second = (u.toMultiset.map e).map Fin.val
    simp only [Multiset.map_map]
    rfl
  have hv : v.toMultiset = {p.val.1, p.val.2} :=
    (congrArg Sym.toMultiset (orderedPairSym.apply_symm_apply v)).symm
  have hpairs : p.val ∈ pairSet a := by simpa [pairSet] using p.property
  refine ⟨p.val, ⟨hpairs, ?_⟩, ?_⟩
  · rw [hmaps, hv]
    rfl
  · intro r hr
    have hrle : r.1 ≤ r.2 := by simpa [pairSet] using hr.1
    have h := hr.2
    rw [hmaps, hv] at h
    change ({p.val.1, p.val.2} : Multiset (Fin a)).map Fin.val =
      ({r.1, r.2} : Multiset (Fin a)).map Fin.val at h
    have hp : p = (⟨r, hrle⟩ : OrderedPair (Fin a)) :=
      orderedPair_injective (Multiset.map_injective Fin.val_injective h)
    exact (congrArg Subtype.val hp).symm

private theorem single_weight (a : ℕ) (ha : 4 ≤ a) :
    (∑ s : Sym (Graded (@third a) 2) 1, q ^ weight (second ∘ Subtype.val) s.toMultiset) =
      ∑ j ∈ Finset.range (a - 1), q ^ j := by
  have h2 : 2 ≤ a := by omega
  rw [slice_weight a 2 h2]
  have h : a - 2 + 1 = a - 1 := by omega
  rw [h, ← Fin.sum_univ_eq_sum_range]
  symm
  refine Fintype.sum_equiv Sym.oneEquiv _ _ ?_
  intro j
  change q ^ j.val = q ^ weight Fin.val ({j} : Multiset (Fin (a - 1)))
  simp [weight]

private theorem pair_weight (a : ℕ) (ha : 4 ≤ a) :
    (∑ s : Sym (Graded (@third a) 1) 2, q ^ weight (second ∘ Subtype.val) s.toMultiset) =
      pairPoly a := by
  have h1 : 1 ≤ a := by omega
  rw [slice_weight a 1 h1, Nat.sub_add_cancel h1, pair_sym_sum]

private theorem pair_gaussian (a : ℕ) (ha : 4 ≤ a) : pairPoly a = gaussian (a + 1) 2 := by
  have h1 : 1 ≤ a := by omega
  have h : a - 1 + 2 = a + 1 := by omega
  rw [← h, ← rectangle, Nat.sub_add_cancel h1, pair_sym_sum]

private theorem sum_pattern (a b k r : ℕ) (hk : k ≠ 0) (hr : r ≤ b) :
    ∑ s ∈ Finset.univ.filter (hasPattern a b k r), term a b s =
      (∑ u : Sym (Graded (@third a) k) r, q ^ weight (second ∘ Subtype.val) u.toMultiset) *
      gaussian (a + (b - r)) (b - r) := by
  classical
  simp_rw [term_eq]
  rw [Finset.sum_subtype (p := hasPattern a b k r) _ (fun s => by simp)]
  change (∑ s : Pattern (@third a) b k r, q ^ weight second (Sym.toMultiset s.1)) = _
  rw [pattern_weight third second hk hr, slice_weight a 0 (Nat.zero_le _) (b - r)]
  simpa only [Nat.sub_zero] using congrArg (fun x =>
    (∑ u : Sym (Graded (@third a) k) r, q ^ weight (second ∘ Subtype.val) u.toMultiset) * x)
    (rectangle (b - r) a)
