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

end
end FoulkesThirdTwoProof
