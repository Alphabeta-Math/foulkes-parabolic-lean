import FoulkesThreeRow.GaussianRectangleEnumeration
import FoulkesThreeRow.UnorderedIntersectionTripleWeights
namespace FoulkesThirdTwoProof

open Multiset
open scoped BigOperators
noncomputable section
open Classical

private def q : Polynomial ℚ := Polynomial.X

private def gaussianInt : ℕ → ℕ → Polynomial ℤ :=
  Nat.rec (motive := fun _ => ℕ → Polynomial ℤ)
    (fun | 0 => 1 | _ + 1 => 0)
    (fun _ previous => fun
      | 0 => 1
      | k + 1 => previous k + (Polynomial.X : Polynomial ℤ) ^ (k + 1) * previous (k + 1))

private def gaussian (u v : ℕ) : Polynomial ℚ :=
  Polynomial.map (Int.castRingHom ℚ) (gaussianInt u v)

private def weight {α : Type*} (f : α → ℕ) (s : Multiset α) : ℕ :=
  (s.map f).sum

private theorem map_pmap_forget {α β : Type*} {p : α → Prop} (f : ∀ x, p x → β)
    (g : β → α) (s : Multiset α) (hs : ∀ x ∈ s, p x)
    (h : ∀ x hx, g (f x hx) = x) :
    (s.pmap f hs).map g = s := by
  rw [Multiset.map_pmap]
  simp_rw [h]
  simp [Multiset.pmap_eq_map]

private theorem restore_zeros {s : Multiset ℕ} {n : ℕ} (hn : s.card = n) :
    s.filter (· ≠ 0) + Multiset.replicate (n - (s.filter (· ≠ 0)).card) 0 = s := by
  have split := Multiset.filter_add_not (· = (0 : ℕ)) s
  have cards := congrArg Multiset.card split
  rw [Multiset.card_add, hn] at cards
  change (s.filter (· = 0)).card + (s.filter (· ≠ 0)).card = n at cards
  have zeros : s.filter (· = 0) =
      Multiset.replicate (n - (s.filter (· ≠ 0)).card) 0 := by
    have hc : (s.filter (· = 0)).card = n - (s.filter (· ≠ 0)).card := by omega
    rw [← hc]
    exact Multiset.eq_replicate_of_mem (fun j hj => (Multiset.mem_filter.mp hj).2)
  rw [← zeros, add_comm]
  exact split

private def rect (b c n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.restricted n (· ≤ c)).filter (fun p => p.parts.card ≤ b)

private theorem mem_rect {b c n : ℕ} {p : Nat.Partition n} :
    p ∈ rect b c n ↔ (∀ j ∈ p.parts, j ≤ c) ∧ p.parts.card ≤ b := by
  simp [rect, Nat.Partition.restricted]

-- Alphabeta Math, §1 rectangle convention and Lemma 2, weight-zero step.
-- Removing zero coordinates gives a partition of exactly the required degree.
-- The prescribed bag size makes zero padding unique, even in degree zero.
private def eraseZeros (b c n : ℕ)
    (s : {s : Sym (Fin (c + 1)) b // weight Fin.val (Sym.toMultiset s.1) = n}) :
    {p : Nat.Partition n // p ∈ rect b c n} := by
  let xs := (Sym.toMultiset s.1).map Fin.val
  have hc : xs.card = b := by simp [xs]
  let p := Nat.Partition.ofSums n xs s.property
  refine ⟨p, mem_rect.mpr ⟨?_, ?_⟩⟩
  · intro j hj
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_filter.mp hj).1
    exact Nat.le_of_lt_succ x.isLt
  · rw [← hc]
    exact Multiset.card_le_card (Multiset.filter_le _ _)

private theorem eraseZeros_injective (b c n : ℕ) :
    Function.Injective (eraseZeros b c n) := by
  intro s t h
  have hp := congrArg (fun p : {p : Nat.Partition n // p ∈ rect b c n} => p.val.parts) h
  change ((Sym.toMultiset s.1).map Fin.val).filter (· ≠ 0) =
    ((Sym.toMultiset t.1).map Fin.val).filter (· ≠ 0) at hp
  have hs := restore_zeros (s := (Sym.toMultiset s.1).map Fin.val) (n := b) (by simp)
  have ht := restore_zeros (s := (Sym.toMultiset t.1).map Fin.val) (n := b) (by simp)
  rw [hp, ht] at hs
  exact Subtype.ext (Sym.ext (Multiset.map_injective Fin.val_injective hs.symm))

private theorem eraseZeros_surjective (b c n : ℕ) :
    Function.Surjective (eraseZeros b c n) := by
  intro p
  obtain ⟨hbound, hcard⟩ := mem_rect.mp p.property
  let xs := p.val.parts + Multiset.replicate (b - p.val.parts.card) 0
  have hxs : xs.card = b := by
    simp only [xs, Multiset.card_add, Multiset.card_replicate]
    omega
  have hb : ∀ j ∈ xs, j < c + 1 := by
    intro j hj
    rcases Multiset.mem_add.mp hj with hj | hj
    · exact Nat.lt_succ_of_le (hbound j hj)
    · rw [Multiset.eq_of_mem_replicate hj]
      exact Nat.zero_lt_succ _
  let ys := xs.pmap (fun j hj => (⟨j, hj⟩ : Fin (c + 1))) hb
  have hys : ys.map Fin.val = xs :=
    map_pmap_forget _ _ _ _ (fun _ _ => rfl)
  have hw : weight Fin.val ys = n := by
    unfold weight
    rw [hys]
    simp [xs, p.val.parts_sum]
  refine ⟨⟨⟨ys, by simpa [ys] using hxs⟩, hw⟩, Subtype.ext (Nat.Partition.ext ?_)⟩
  change (ys.map Fin.val).filter (· ≠ 0) = p.val.parts
  rw [hys, show xs = _ from rfl, Multiset.filter_add]
  have hp : p.val.parts.filter (· ≠ 0) = p.val.parts :=
    Multiset.filter_eq_self.mpr fun j hj => (p.val.parts_pos hj).ne'
  have hz : (Multiset.replicate (b - p.val.parts.card) (0 : ℕ)).filter (· ≠ 0) = 0 :=
    Multiset.filter_eq_nil.mpr fun j hj => by simp [Multiset.eq_of_mem_replicate hj]
  rw [hp, hz, add_zero]

private theorem rectangle (b c : ℕ) :
    (∑ s : Sym (Fin (c + 1)) b, q ^ weight Fin.val s.toMultiset) =
      gaussian (c + b) b := by
  classical
  ext n
  have hrect : (gaussian (c + b) b).coeff n = ((rect b c n).card : ℚ) :=
    GaussianRectangleEnumeration.2 b c n
  rw [Polynomial.finsetSum_coeff, hrect]
  simp only [q, Polynomial.coeff_X_pow]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilter :
      (Finset.univ.filter (fun s : Sym (Fin (c + 1)) b => n = weight Fin.val s.toMultiset)) =
      Finset.univ.filter (fun s : Sym (Fin (c + 1)) b => weight Fin.val s.toMultiset = n) := by
    ext s
    simp [eq_comm]
  rw [hfilter]
  have h := Fintype.card_congr (Equiv.ofBijective (eraseZeros b c n)
    ⟨eraseZeros_injective b c n, eraseZeros_surjective b c n⟩)
  simp only [Fintype.card_subtype, Fintype.card_coe] at h
  simpa [Finset.sum_const, nsmul_eq_mul, h]

private def OrderedPair (α : Type*) [LE α] := {p : α × α // p.1 ≤ p.2}

private theorem orderedPair_injective {α : Type*} [LinearOrder α] :
    Function.Injective (fun p : OrderedPair α => ({p.val.1, p.val.2} : Multiset α)) := by
  rintro ⟨⟨x, y⟩, hxy⟩ ⟨⟨z, w⟩, hzw⟩ h
  change ({x, y} : Multiset α) = {z, w} at h
  have hx : x = z ∨ x = w := by
    have hm : x ∈ ({z, w} : Multiset α) := h ▸ (by simp : x ∈ ({x, y} : Multiset α))
    simpa using hm
  have hz : z = x ∨ z = y := by
    have hm : z ∈ ({x, y} : Multiset α) := h.symm ▸ (by simp : z ∈ ({z, w} : Multiset α))
    simpa using hm
  have hxz : x = z := le_antisymm
    (hz.elim (fun he => he.ge) (fun he => he ▸ hxy))
    (hx.elim (fun he => he.ge) (fun he => by rw [he]; exact hzw))
  subst z
  have hyw : y = w := by
    change x ::ₘ ({y} : Multiset α) = x ::ₘ ({w} : Multiset α) at h
    simpa using (Multiset.cons_inj_right x).mp h
  subst w
  rfl

private def orderedPairSym {α : Type*} [LinearOrder α] : OrderedPair α ≃ Sym α 2 :=
  Equiv.ofBijective (fun p => ⟨{p.val.1, p.val.2}, by simp⟩) (by
    constructor
    · intro p r h
      exact orderedPair_injective (congrArg Sym.toMultiset h)
    · intro s
      obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.mp (Sym.card_coe (s := s))
      rcases le_total x y with h | h
      · exact ⟨⟨(x, y), h⟩, Sym.ext hxy.symm⟩
      · exact ⟨⟨(y, x), h⟩, Sym.ext ((Multiset.pair_comm y x).trans hxy.symm)⟩)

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
    have hc (k : ℕ) := Multiset.card_le_card (Multiset.filter_le (fun x => grade x = k) s)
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
    change (grade x + weight grade s = 0 ↔ _) ∧
      (grade x + weight grade s = 1 ↔ _) ∧ (grade x + weight grade s = 2 ↔ _)
    simp only [keep, Multiset.filter_cons, Multiset.card_cons]
    by_cases hz : grade x = 0
    · simp [hz, ← keep]
      omega
    by_cases ho : grade x = 1
    · simp [ho, ← keep]
      omega
    by_cases ht : grade x = 2
    · simp [ht, ← keep]
      omega
    · simp [hz, ho, ht, ← keep]
      omega

private def Graded {α : Type*} (grade : α → ℕ) (k : ℕ) := {x : α // grade x = k}

private instance {α : Type*} [Fintype α] (grade : α → ℕ) (k : ℕ) :
    Fintype (Graded grade k) := inferInstanceAs (Fintype {x : α // grade x = k})

private def view {α : Type*} (grade : α → ℕ) (k : ℕ) (s : Multiset α)
    {r : ℕ} (hr : (keep grade k s).card = r) : Sym (Graded grade k) r :=
  ⟨(keep grade k s).pmap Subtype.mk (fun _ hx => (Multiset.mem_filter.mp hx).2),
    by simpa using hr⟩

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
  · rw [if_pos h]
    exact Multiset.filter_eq_self.mpr fun x hx => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
      exact y.property.trans h
  · rw [if_neg h]
    exact Multiset.filter_eq_nil.mpr fun x hx hgrade => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
      exact h (y.property.symm.trans hgrade)

private def Pattern {α : Type*} (grade : α → ℕ) (b k r : ℕ) :=
  {s : Sym α b // (keep grade k s.toMultiset).card = r ∧
    (keep grade 0 s.toMultiset).card = b - r}

private instance {α : Type*} [Fintype α] [DecidableEq α]
    (grade : α → ℕ) (b k r : ℕ) : Fintype (Pattern grade b k r) :=
  inferInstanceAs (Fintype (Subtype _))

private theorem pattern_split {α : Type*} {grade : α → ℕ} {b k r : ℕ}
    (hk : k ≠ 0) (hr : r ≤ b) (s : Pattern grade b k r) :
    keep grade k (Sym.toMultiset s.1) + keep grade 0 (Sym.toMultiset s.1) =
      Sym.toMultiset s.1 := by
  let xs := Sym.toMultiset s.1
  have hsub : keep grade 0 xs ≤ xs.filter (fun x => grade x ≠ k) :=
    Multiset.monotone_filter_right xs (fun x h hx => hk (hx.symm.trans h))
  have hle : keep grade k xs + keep grade 0 xs ≤ xs := by
    calc
      _ ≤ keep grade k xs + xs.filter (fun x => grade x ≠ k) := add_le_add_left hsub _
      _ = xs := Multiset.filter_add_not _ _
  apply Multiset.eq_of_le_of_card_le hle
  rw [Multiset.card_add, s.property.1, s.property.2, Sym.card_coe, Nat.add_sub_of_le hr]

private def merge {α : Type*} (grade : α → ℕ) {b k r : ℕ}
    (hk : k ≠ 0) (hr : r ≤ b)
    (p : Sym (Graded grade k) r × Sym (Graded grade 0) (b - r)) :
    Pattern grade b k r := by
  let xs := p.1.toMultiset.map Subtype.val + p.2.toMultiset.map Subtype.val
  have hcard : xs.card = b := by simp [xs, Nat.add_sub_of_le hr]
  refine ⟨⟨xs, hcard⟩, ?_⟩
  change (keep grade k xs).card = r ∧ (keep grade 0 xs).card = b - r
  have hadd (l : ℕ) : keep grade l xs =
    keep grade l (p.1.toMultiset.map Subtype.val) +
      keep grade l (p.2.toMultiset.map Subtype.val) := Multiset.filter_add _ _ _
  simp only [hadd, keep_graded, if_pos rfl, if_neg hk, if_neg (Ne.symm hk),
    Multiset.zero_add, Multiset.add_zero, Multiset.card_map, Sym.card_coe, and_self]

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
      change keep grade k (_ + _) = _
      exact (Multiset.filter_add _ _ _).trans (by simp [keep_graded, hk, Ne.symm hk])
    · apply Sym.ext
      apply Multiset.map_injective Subtype.val_injective
      rw [view_map]
      change keep grade 0 (_ + _) = _
      exact (Multiset.filter_add _ _ _).trans (by simp [keep_graded, hk, Ne.symm hk])
  right_inv s := by
    apply Subtype.ext
    apply Sym.ext
    change (view grade k _ _).toMultiset.map Subtype.val +
      (view grade 0 _ _).toMultiset.map Subtype.val = _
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
  rw [← Fintype.sum_prod_type]
  refine Fintype.sum_equiv (splitEquiv grade hk hr).symm _ _ ?_
  intro s
  change q ^ weight f (Sym.toMultiset s.1) =
    q ^ weight (f ∘ Subtype.val)
      (view grade k (Sym.toMultiset s.1) s.property.1).toMultiset *
    q ^ weight (f ∘ Subtype.val)
      (view grade 0 (Sym.toMultiset s.1) s.property.2).toMultiset
  simp only [← pow_add, weight, ← Multiset.map_map, view_map]
  rw [← Multiset.sum_add, ← Multiset.map_add, pattern_split hk hr s]

end
end FoulkesThirdTwoProof
