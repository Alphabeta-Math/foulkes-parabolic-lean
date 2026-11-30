import CodeSpec
import Tree

namespace KohExpansionProof

open Finset
open KohGapProof
open scoped BigOperators

private theorem columnCons (s : Multiset Nat) (m h : Nat) :
    column (m ::ₘ s) h = (if h < m then 1 else 0) + column s h := by
  by_cases hh : h < m <;> simp [column, hh, add_comm]

theorem columnSum_min (s : Multiset Nat) (j : Nat) :
    columnSum s j = (s.map (min j)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [columnSum, column]
  | cons m s ih =>
    simp only [columnSum, columnCons, sum_add_distrib]
    change (∑ h ∈ range j, if h < m then (1 : Nat) else 0) + columnSum s j = _
    rw [ih, ← card_filter]
    have hf : (range j).filter (· < m) = range (min j m) := by
      ext h
      simp [lt_min_iff]
    simp [hf]

private def shiftAt (s : Multiset Nat) (k : Nat) : Nat :=
  ∑ h ∈ range k, column s h * (column s h - 1)

private theorem columnInactive {s : Multiset Nat} {m h : Nat}
    (hs : ∀ a ∈ s, a ≤ m) (hh : m ≤ h) : column s h = 0 := by
  unfold column
  have hz : s.filter (fun p => h < p) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro a ha
    have := hs a ha
    omega
  simp [hz]

private theorem shiftConsMax {s : Multiset Nat} {m k : Nat} (hm : m ≤ k)
    (hs : ∀ a ∈ s, a ≤ m) :
    shiftAt (m ::ₘ s) k = shiftAt s k + 2 * s.sum := by
  have hx : columnSum s k = s.sum := by
    rw [columnSum_min]
    have hmapped : s.map (min k) = s := by
      calc
        _ = s.map id := Multiset.map_congr rfl (fun x hx => min_eq_right ((hs _ hx).trans hm))
        _ = _ := Multiset.map_id _
    rw [hmapped]
  unfold shiftAt
  conv_rhs => rw [← hx, columnSum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro h hh
  rw [columnCons]
  by_cases hp : h < m
  · simp only [hp, ite_true]
    have tid (u : Nat) : (1 + u) * (1 + u - 1) = u * (u - 1) + 2 * u := by
      cases u with
      | zero => simp
      | succ u =>
        simp only [Nat.add_sub_cancel, show 1 + (u + 1) - 1 = u + 1 by omega]
        ring
    exact tid _
  · have hz : column s h = 0 := columnInactive hs (by omega)
    simp [hp, hz]

theorem codeRank_shift {cs : Code} (ho : cs.Pairwise codeOrder) (k : Nat)
    (hk : ∀ p ∈ cs, p.1 ≤ k) :
    codeRank cs = (shiftAt (↑(cs.map Prod.fst)) k : Int) + (cs.map Prod.snd).sum := by
  induction cs with
  | nil => simp [codeRank, shiftAt, column]
  | cons p cs ih =>
    obtain ⟨hm, hcs⟩ := List.pairwise_cons.mp ho
    have hpk := hk p (List.mem_cons_self ..)
    have hp : ∀ a ∈ (↑(cs.map Prod.fst) : Multiset Nat), a ≤ p.1 := by
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
      exact (hm q hq).1
    simp only [codeRank, List.map_cons, List.sum_cons, ← Multiset.cons_coe]
    rw [ih hcs (fun q hq => hk q (List.mem_cons_of_mem _ hq)), shiftConsMax hpk hp]
    push_cast
    rw [Multiset.map_coe, Multiset.sum_coe]
    ring

def codePartition {l k : Nat} (cs : Code) (h : ClosedCode l k cs) : Nat.Partition k where
  parts := ↑(cs.map Prod.fst)
  parts_pos := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
    exact (h.bounded q hq).1
  parts_sum := by simpa using h.mass

theorem codeWidth {l k : Nat} {cs : Code} (h : ClosedCode l k cs) (j : Nat) :
    width l cs j = ((l : Int) + 1) * (j : Int) -
      2 * (columnSum (codePartition cs h).parts j : Int) := by
  unfold width cutMass
  rw [columnSum_min]
  change (j : Int) * ((l : Int) + 1) - 2 * ((cs.map fun p => min j p.1).sum : Int) =
    ((l : Int) + 1) * (j : Int) -
      2 * (((Multiset.map (min j) (↑(cs.map Prod.fst) : Multiset Nat)).sum : Nat) : Int)
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
  simp only [Function.comp_def]
  ring

theorem codePartitionWidths {n k : Nat} {cs : Code} (h : ClosedCode (n + 1) k cs) :
    WidthsValid n (codePartition cs h) := by
  intro j hj
  change j ∈ (↑(cs.map Prod.fst) : Multiset Nat).toFinset at hj
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp (Multiset.mem_toFinset.mp hj))
  have hw := codeWidth h p.1
  have hc := (h.bounded p hp).2
  change 0 ≤ ((n : Int) + 2) * (p.1 : Int) -
    2 * (columnSum (codePartition cs h).parts p.1 : Int)
  push_cast only [Nat.cast_add, Nat.cast_one] at hw
  rw [← show (n : Int) + 1 + 1 = (n : Int) + 2 by ring, ← hw]
  exact hc.1.trans hc.2

theorem codePartitionRank {l k : Nat} {cs : Code} (h : ClosedCode l k cs) :
    codeRank cs = (rootShift (codePartition cs h) : Int) + (cs.map Prod.snd).sum := by
  apply codeRank_shift h.ordered
  intro p hp
  have hm : p.1 ∈ (codePartition cs h).parts :=
    Multiset.mem_coe.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hsum := (codePartition cs h).parts_sum
  have hle := Multiset.le_sum_of_mem hm
  omega

end KohExpansionProof

#print axioms KohExpansionProof.codePartitionWidths
#print axioms KohExpansionProof.codePartitionRank
