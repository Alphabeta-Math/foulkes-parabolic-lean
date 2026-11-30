import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.GaussianRectangleEnumeration
import FoulkesThreeRow.UnorderedIntersectionTripleWeights

set_option maxHeartbeats 2000000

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
-- Nat.Partition.ofSums removes zeros while preserving the required degree.
-- The prescribed bag size makes zero padding unique, even in degree zero.
-- Mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0).
-- https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/Combinatorics/Enumerative/Partition/Basic.lean#L85-L96
private def eraseZeros (b c n : ℕ)
    (s : {s : Sym (Fin (c + 1)) b // weight Fin.val s.toMultiset = n}) :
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
  simp only [Fintype.card_subtype] at h
  simp [Finset.sum_const, nsmul_eq_mul, h]

private abbrev OrderedPair (α : Type*) [LE α] := {p : α × α // p.1 ≤ p.2}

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

/-
Alphabeta Math, §2, proof of Lemma 2, third-weight cases 0, 1 and 2.
For the weight-two case we make the article's splitting explicit as an
equivalence of finite types. This proves the weighted products directly,
including the existence and uniqueness of the weakly increasing pair.
The configuration already consists of the multisets in the reviewed
endpoint. UnorderedIntersectionTripleWeights supplies their character
interpretation upstream. No character hypothesis is needed in this count.

The exact rectangle coefficient supplier is GaussianRectangleEnumeration.2.
Its q-Pascal polynomial is definitionally the Nat.rec polynomial here. The
supplier carries the connection to AxiomMath/QBinomialTrace, revision
78101ae7e977d8c415c05bf7c3aafd548120ca8f (MIT).
https://github.com/AxiomMath/QBinomialTrace/blob/78101ae7e977d8c415c05bf7c3aafd548120ca8f/QBinomialTrace/solution.lean#L47-L249

The inspected 18 March 2020 NSF preprint of Dörfler–Ikenmeyer–Panova,
Proposition 4.5 (PDF p. 10), uses [a]_q for repetition, and Proposition 4.8
(PDF p. 12) propagates it. Two copies with middle coordinate j have degree
j+j, so the repeated contribution uses [a]_(q²). For (a,b,λ)=(4,4,(11,3,2)),
the article's six direct counts yield 14-10-9+5+4-3=1, while the printed
individual formula yields 3. The diagonal proof below follows the already
corrected Lemma 2. The scope is the inspected preprint's individual formulas.
https://par.nsf.gov/servlets/purl/10173796#page=10
-/
private theorem endpoint (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) :
    (∀ s : Sym (Triple a) b, coordinate a b 2 s = 2 ↔
      hasPattern a b 2 1 s ∨ hasPattern a b 1 2 s) ∧
    (∑ s ∈ Finset.univ.filter (hasPattern a b 2 1), term a b s) =
      (∑ j ∈ Finset.range (a - 1), q ^ j) * gaussian (a + (b - 1)) (b - 1) ∧
    (∀ s : Sym (Triple a) b, hasPattern a b 1 2 s →
      ∃! p : Fin a × Fin a, p ∈ pairSet a ∧
        (keep third 1 s.toMultiset).map second = Multiset.ofList [p.1.val, p.2.val]) ∧
    pairPoly a = gaussian (a + 1) 2 ∧
    (∀ j : Fin a, pairTerm (j, j) = q ^ (2 * j.val)) ∧
    (∑ s ∈ Finset.univ.filter (fun s : Sym (Triple a) (b - 2) => coordinate a (b - 2) 2 s = 0),
      term a (b - 2) s) = gaussian (a + (b - 2)) (b - 2) ∧
    (∑ s ∈ Finset.univ.filter (hasPattern a b 1 2), term a b s) =
      pairPoly a * gaussian (a + (b - 2)) (b - 2) := by
  refine ⟨classify_two a b hb, ?_, unique_pair a b ha, pair_gaussian a ha,
    ?_, zero_weight_sum a (b - 2), ?_⟩
  · rw [sum_pattern a b 2 1 (by decide) (by omega), single_weight a ha]
  · intro j
    change q ^ (j.val + j.val) = q ^ (2 * j.val)
    rw [two_mul]
  · rw [sum_pattern a b 1 2 (by decide) (by omega), pair_weight a ha]

end
end FoulkesThirdTwoProof

theorem UnorderedCoordinatePairGeneratingFunction : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let q : Polynomial Rat := Polynomial.X
  let qInteger : Nat → Polynomial Rat :=
    fun s => Finset.sum (Finset.range s) (fun j => q ^ j)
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
  let P : Nat → Nat → Polynomial Rat := fun n c => gaussian (c + n) n
  let Triple := { t : Fin 3 → Fin (a + 1) //
    Finset.sum Finset.univ (fun i => (t i).val) = a }
  let coordinateSum (n : Nat) (i : Fin 3) (m : Sym Triple n) : Int :=
    Multiset.sum (Multiset.map (fun t : Triple => Int.ofNat (t.val i).val) (Sym.toMultiset m))
  let withThird (n k : Nat) (m : Sym Triple n) : Multiset Triple :=
    Multiset.filter (fun t : Triple => (t.val 2).val = k) (Sym.toMultiset m)
  let thirdCount (n k : Nat) (m : Sym Triple n) : Nat :=
    Multiset.card (withThird n k m)
  let tripleTerm (n : Nat) (m : Sym Triple n) : Polynomial Rat :=
    q ^ (coordinateSum n 1 m).toNat
  let oneTwo (m : Sym Triple b) : Prop :=
    thirdCount b 2 m = 1 ∧ thirdCount b 0 m = b - 1
  let twoOnes (m : Sym Triple b) : Prop :=
    thirdCount b 1 m = 2 ∧ thirdCount b 0 m = b - 2
  let pairs : Finset (Fin a × Fin a) :=
    Finset.filter (fun p : Fin a × Fin a => p.1 ≤ p.2) Finset.univ
  let pairTerm (p : Fin a × Fin a) : Polynomial Rat := q ^ (p.1.val + p.2.val)
  let pairPolynomial := Finset.sum pairs pairTerm
  (∀ m : Sym Triple b, coordinateSum b 2 m = 2 ↔ oneTwo m ∨ twoOnes m) ∧
  Finset.sum (Finset.filter oneTwo Finset.univ) (tripleTerm b) =
    qInteger (a - 1) * P (b - 1) a ∧
  (∀ m : Sym Triple b, twoOnes m →
    ∃! p : Fin a × Fin a, p ∈ pairs ∧
      Multiset.map (fun t : Triple => (t.val 1).val) (withThird b 1 m) =
        Multiset.ofList [p.1.val, p.2.val]) ∧
  pairPolynomial = gaussian (a + 1) 2 ∧
  (∀ j : Fin a, pairTerm (j, j) = q ^ (2 * j.val)) ∧
  Finset.sum (Finset.filter (fun m : Sym Triple (b - 2) =>
    coordinateSum (b - 2) 2 m = 0) Finset.univ) (tripleTerm (b - 2)) = P (b - 2) a ∧
  Finset.sum (Finset.filter twoOnes Finset.univ) (tripleTerm b) =
    pairPolynomial * P (b - 2) a
) :=
(by
  intro a b ha hb
  dsimp only
  exact FoulkesThirdTwoProof.endpoint a b ha hb)

#print axioms UnorderedCoordinatePairGeneratingFunction
