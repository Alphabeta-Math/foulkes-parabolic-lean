import Histogram

namespace KohGapProof

open scoped BigOperators
open Finset Polynomial
noncomputable section

-- A rigging is the multiset of the coordinates for a single part size.
-- The i-th gap counts occurrences of coordinate i, including coordinate zero.
def marksOfHist : List Int → Multiset Nat
  | [] => 0
  | x :: xs => Multiset.replicate x.toNat 0 + (marksOfHist xs).map Nat.succ

theorem marksBound {xs : List Int} {a : Nat} (h : a ∈ marksOfHist xs) : a < xs.length := by
  induction xs generalizing a with
  | nil => simp [marksOfHist] at h
  | cons x xs ih =>
    rw [marksOfHist, Multiset.mem_add] at h
    rcases h with h | h
    · have he := Multiset.eq_of_mem_replicate h
      simp [he]
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp h
      simpa using ih hb

theorem marksCard {xs : List Int} (hx : ∀ a ∈ xs, 0 ≤ a) :
    ((marksOfHist xs).card : Int) = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx₀ := hx x (List.mem_cons_self ..)
    have hxs : ∀ a ∈ xs, 0 ≤ a := fun a ha => hx a (List.mem_cons_of_mem _ ha)
    simp only [marksOfHist, Multiset.card_add, Multiset.card_replicate, Multiset.card_map,
      List.sum_cons, Nat.cast_add, Int.toNat_of_nonneg hx₀, ih hxs]

private theorem sumSucc (s : Multiset Nat) :
    (s.map Nat.succ).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    omega

theorem marksRank {xs : List Int} (hx : ∀ a ∈ xs, 0 ≤ a) :
    ((marksOfHist xs).sum : Int) = rank xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hxs : ∀ a ∈ xs, 0 ≤ a := fun a ha => hx a (List.mem_cons_of_mem _ ha)
    simp only [marksOfHist, Multiset.sum_add, Multiset.sum_replicate, smul_zero, zero_add,
      sumSucc, Nat.cast_add, marksCard hxs, ih hxs, rank]
    ac_rfl

theorem marksCountZero (x : Int) (xs : List Int) :
    (marksOfHist (x :: xs)).count 0 = x.toNat := by
  simp [marksOfHist]

theorem marksInjective {xs ys : List Int}
    (hx : ∀ a ∈ xs, 0 ≤ a) (hy : ∀ a ∈ ys, 0 ≤ a)
    (hl : xs.length = ys.length) (hm : marksOfHist xs = marksOfHist ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have he := congrArg (Multiset.count 0) hm
      simp only [marksCountZero] at he
      have hx₀ := hx x (List.mem_cons_self ..)
      have hy₀ := hy y (List.mem_cons_self ..)
      have hxy : x = y := by omega
      subst y
      congr 1
      apply ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun a ha => hy a (List.mem_cons_of_mem _ ha)) (by simpa using hl)
      simp only [marksOfHist, add_right_inj] at hm
      exact Multiset.map_injective Nat.succ_injective hm

theorem marksSurjective (l : Nat) {s : Multiset Nat} (hs : ∀ a ∈ s, a < l) :
    ∃ xs : List Int, xs.length = l ∧ (∀ a ∈ xs, 0 ≤ a) ∧ marksOfHist xs = s := by
  induction l generalizing s with
  | zero =>
    have he : s = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (fun a ha => (Nat.not_lt_zero a) (hs a ha))
    subst s
    exact ⟨[], rfl, by simp, rfl⟩
  | succ l ih =>
    let positives := s.filter (fun i => 0 < i)
    let smaller := positives.map Nat.pred
    have hsmall : ∀ a ∈ smaller, a < l := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨hbs, hbp⟩ := Multiset.mem_filter.mp hb
      have ht := hs b hbs
      change b - 1 < l
      omega
    obtain ⟨xs, hl, hpos, he⟩ := ih hsmall
    have hsucc : smaller.map Nat.succ = positives := by
      rw [Multiset.map_map]
      calc
        _ = positives.map id := by
          apply Multiset.map_congr rfl
          intro a ha
          have := (Multiset.mem_filter.mp ha).2
          exact Nat.succ_pred_eq_of_pos this
        _ = _ := Multiset.map_id _
    have d : Multiset.replicate (s.count 0) 0 + positives = s := by
      apply Multiset.ext.mpr
      intro a
      by_cases ha : a = 0
      · subst a
        simp [positives]
      · have hpa : 0 < a := Nat.pos_of_ne_zero ha
        have hn : a ∉ Multiset.replicate (s.count 0) (0 : Nat) :=
          fun h => ha (Multiset.eq_of_mem_replicate h)
        simp [positives, hpa, Multiset.count_eq_zero_of_notMem hn]
    refine ⟨(s.count 0 : Int) :: xs, by simp [hl], ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Int.natCast_nonneg _
      · exact hpos _ ha
    · simpa only [marksOfHist, Int.toNat_natCast, he, hsucc] using d

def riggings (w d : Nat) : Finset (Multiset Nat) :=
  (histograms (w + 1) d).image marksOfHist

theorem mem_riggings {w d : Nat} {s : Multiset Nat} :
    s ∈ riggings w d ↔ s.card = d ∧ ∀ a ∈ s, a ≤ w := by
  constructor
  · intro h
    obtain ⟨xs, hxs, rfl⟩ := mem_image.mp h
    obtain ⟨hl, hs, hn⟩ := mem_histograms.mp hxs
    refine ⟨by exact_mod_cast (marksCard hn).trans hs, ?_⟩
    intro a ha
    have hb := marksBound ha
    omega
  · rintro ⟨hc, hb⟩
    obtain ⟨xs, hl, hn, rfl⟩ := marksSurjective (w + 1) (fun a ha => Nat.lt_succ_of_le (hb a ha))
    exact mem_image.mpr ⟨xs, mem_histograms.mpr ⟨hl, (marksCard hn).symm.trans (by rw [hc]), hn⟩, rfl⟩

theorem sum_riggings (w d : Nat) :
    ∑ s ∈ riggings w d, (X : Polynomial Rat) ^ s.sum = histogramPoly (w + 1) d := by
  unfold riggings histogramPoly
  rw [sum_image]
  · apply sum_congr rfl
    intro xs hxs
    have hr := marksRank (mem_histograms.mp hxs).2.2
    rw [← hr, Int.toNat_natCast]
  · intro xs hxs ys hys h
    obtain ⟨hl, _, ha⟩ := mem_histograms.mp hxs
    obtain ⟨hl', _, ha'⟩ := mem_histograms.mp hys
    exact marksInjective ha ha' (hl.trans hl'.symm) h

end
end KohGapProof

#print axioms KohGapProof.mem_riggings
#print axioms KohGapProof.sum_riggings
