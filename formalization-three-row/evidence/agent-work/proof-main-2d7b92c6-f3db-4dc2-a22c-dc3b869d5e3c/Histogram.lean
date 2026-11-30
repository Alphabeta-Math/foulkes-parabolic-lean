import Gap

namespace KohGapProof

open Finset Polynomial
open scoped BigOperators
noncomputable section

def histograms : Nat → Nat → Finset (List Int)
  | 0, k => if k = 0 then {[]} else ∅
  | l + 1, k => (range (k + 1)).biUnion fun x =>
    (histograms l (k - x)).image (fun xs => (x : Int) :: xs)

theorem mem_histograms {l k : Nat} {xs : List Int} :
    xs ∈ histograms l k ↔ xs.length = l ∧ xs.sum = (k : Int) ∧ ∀ x ∈ xs, 0 ≤ x := by
  induction l generalizing k xs with
  | zero =>
    cases k with
    | zero => cases xs <;> simp [histograms]
    | succ k =>
      cases xs with
      | nil =>
        simp [histograms]
        omega
      | cons x xs => simp [histograms]
  | succ l ih =>
    constructor
    · intro h
      obtain ⟨x, hx, ht⟩ := mem_biUnion.mp h
      obtain ⟨xs, hs, rfl⟩ := mem_image.mp ht
      have hxk : x ≤ k := Nat.le_of_lt_succ (mem_range.mp hx)
      obtain ⟨hl, hm, ha⟩ := ih.mp hs
      refine ⟨by simp [hl], ?_, ?_⟩
      · simp only [List.sum_cons, hm, Int.ofNat_sub hxk]
        omega
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Int.natCast_nonneg x
        · exact ha y hy
    · rintro ⟨hl, hm, hpos⟩
      cases xs with
      | nil => simp at hl
      | cons x xs =>
        have hx := hpos x (List.mem_cons_self ..)
        have hxt := Int.toNat_of_nonneg hx
        have hxs : 0 ≤ xs.sum := by
          exact List.sum_nonneg (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
        have hxk : x.toNat ≤ k := by simp only [List.sum_cons] at hm; omega
        refine mem_biUnion.mpr ⟨x.toNat, mem_range.mpr (Nat.lt_succ_of_le hxk), ?_⟩
        refine mem_image.mpr ⟨xs, ih.mpr ⟨by simpa using hl, ?_, ?_⟩, by rw [hxt]⟩
        · rw [Int.ofNat_sub hxk, hxt]
          simp only [List.sum_cons] at hm
          omega
        · exact fun y hy => hpos y (List.mem_cons_of_mem _ hy)

theorem rank_nonneg {xs : List Int} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ rank xs := by
  induction xs with
  | nil => simp [rank]
  | cons x xs ih =>
    have hx : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact add_nonneg (List.sum_nonneg hx) (ih hx)

def raiseHead : List Int → List Int
  | [] => []
  | x :: xs => (x + 1) :: xs

theorem raiseHead_injective : Function.Injective raiseHead := by
  intro xs ys h
  cases xs <;> cases ys <;> simp_all [raiseHead]

theorem histogramSplit (l k : Nat) :
    histograms (l + 1) (k + 1) =
      (histograms (l + 1) k).image raiseHead ∪ (histograms l (k + 1)).image (0 :: ·) := by
  ext xs
  simp only [mem_union, mem_image]
  rw [mem_histograms]
  constructor
  · rintro ⟨hl, hs, hh⟩
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      have hl' : xs.length = l := by simpa using hl
      have hn : ∀ y ∈ xs, 0 ≤ y := fun y hy => hh y (List.mem_cons_of_mem _ hy)
      by_cases hx : x = 0
      · subst x
        exact Or.inr ⟨xs, mem_histograms.mpr ⟨hl', by simpa using hs, hn⟩, rfl⟩
      · have hxp := hh x (List.mem_cons_self ..)
        refine Or.inl ⟨(x - 1) :: xs, mem_histograms.mpr ⟨hl, ?_, ?_⟩, ?_⟩
        · simp only [List.sum_cons] at hs ⊢
          omega
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · exact hn y hy
        · simp [raiseHead]
  · rintro (⟨ys, hy, rfl⟩ | ⟨ys, hy, rfl⟩)
    · obtain ⟨hl, hs, hn⟩ := mem_histograms.mp hy
      cases ys with
      | nil => simp at hl
      | cons x xs =>
        refine ⟨hl, ?_, ?_⟩
        · simp only [raiseHead, List.sum_cons, Nat.cast_add, Nat.cast_one] at *
          omega
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · have := hn x (List.mem_cons_self ..)
            omega
          · exact hn y (List.mem_cons_of_mem _ hy)
    · obtain ⟨hl, hs, hn⟩ := mem_histograms.mp hy
      refine ⟨by simp [hl], by simp [hs], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_refl _
      · exact hn y hy

theorem disjointHistogramSplit (l k : Nat) :
    Disjoint ((histograms (l + 1) k).image raiseHead)
      ((histograms l (k + 1)).image (0 :: ·)) := by
  apply disjoint_left.mpr
  intro xs hx hy
  obtain ⟨ys, hys, rfl⟩ := mem_image.mp hx
  obtain ⟨zs, _, hz⟩ := mem_image.mp hy
  obtain ⟨hl, _, hn⟩ := mem_histograms.mp hys
  cases ys with
  | nil => simp at hl
  | cons x xs =>
    have hx := hn x (List.mem_cons_self ..)
    simp only [raiseHead, List.cons.injEq] at hz
    omega

def histogramPoly (l k : Nat) : Polynomial Rat :=
  ∑ xs ∈ histograms l k, (X : Polynomial Rat) ^ (rank xs).toNat

theorem histogramPolySplit (l k : Nat) :
    histogramPoly (l + 1) (k + 1) =
      histogramPoly (l + 1) k + (X : Polynomial Rat) ^ (k + 1) * histogramPoly l (k + 1) := by
  unfold histogramPoly
  rw [histogramSplit, sum_union (disjointHistogramSplit l k),
    sum_image raiseHead_injective.injOn,
    sum_image (show Function.Injective (fun xs : List Int => 0 :: xs) from
      fun _ _ h => (List.cons.inj h).2).injOn, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro xs hx
    cases xs <;> rfl
  · apply sum_congr rfl
    intro xs hx
    have h := (mem_histograms.mp hx).2
    simp only [rank, h.1, Int.toNat_add (Int.natCast_nonneg _) (rank_nonneg h.2),
      Int.toNat_natCast, pow_add]

theorem histogramOne (k : Nat) : histograms 1 k = {[(k : Int)]} := by
  ext xs
  rw [mem_histograms, mem_singleton]
  constructor
  · rintro ⟨hl, hs, _⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    simpa using hs
  · rintro rfl
    simp

theorem histogramZero (l : Nat) : histograms l 0 = {List.replicate l 0} := by
  induction l with
  | zero => simp [histograms]
  | succ l ih =>
    simp [histograms, range_one, ih, List.replicate_succ]

theorem rank_replicate_zero (l : Nat) : rank (List.replicate l 0) = 0 := by
  induction l with
  | zero => rfl
  | succ l ih => simp [List.replicate_succ, rank, ih]

-- The two cases split according to whether the multiplicity of zero vanishes.
-- Removing one zero preserves the rank. Removing an empty zero bin shifts
-- every remaining part up by one, giving the X^k term in the reviewed recursion.
-- This checks the Gaussian normalization by q-Pascal on the actual gap lists.
-- The coefficient enumeration in GaussianRectangleEnumeration applies to the
-- corresponding rectangle after padding. The direct recurrence here avoids
-- transporting that enumeration through padding and transposition.
theorem histogramPoly_eq (gaussianInt : Nat → Nat → Polynomial Int)
    (h0 : ∀ u, gaussianInt u 0 = 1)
    (h00 : ∀ v, gaussianInt 0 (v + 1) = 0)
    (hs : ∀ u v, gaussianInt (u + 1) (v + 1) =
      gaussianInt u v + (X : Polynomial Int) ^ (v + 1) * gaussianInt u (v + 1))
    (n k : Nat) :
    histogramPoly (n + 1) k = Polynomial.map (Int.castRingHom Rat) (gaussianInt (n + k) k) := by
  have hz (u v : Nat) (h : u < v) : gaussianInt u v = 0 := by
    induction u generalizing v with
    | zero =>
      cases v with
      | zero => omega
      | succ v => exact h00 v
    | succ u ih =>
      cases v with
      | zero => omega
      | succ v => rw [hs, ih v (by omega), ih (v + 1) (by omega), mul_zero, add_zero]
  have hd (k : Nat) : gaussianInt k k = 1 := by
    induction k with
    | zero => exact h0 0
    | succ k ih => rw [hs, hz k (k + 1) (by omega), ih, mul_zero, add_zero]
  induction h : n + k using Nat.strong_induction_on generalizing n k with
  | ind u ih =>
    cases n with
    | zero =>
      rw [← h]
      simp [histogramPoly, histogramOne, rank, hd]
    | succ n =>
      cases k with
      | zero => simp [histogramPoly, histogramZero, rank_replicate_zero, h0]
      | succ k =>
        rw [histogramPolySplit]
        have h1 := ih (n + 1 + k) (by omega) (n + 1) k rfl
        have h2 := ih (n + (k + 1)) (by omega) n (k + 1) rfl
        rw [h1, h2]
        have he : n + 1 + (k + 1) = n + (k + 1) + 1 := by omega
        rw [← h, he, hs]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
        rw [show n + 1 + k = n + (k + 1) by omega]

end
end KohGapProof

#print axioms KohGapProof.histogramPolySplit
#print axioms KohGapProof.histogramPoly_eq
