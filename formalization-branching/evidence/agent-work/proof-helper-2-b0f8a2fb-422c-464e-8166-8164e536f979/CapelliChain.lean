import CapelliEvaluationBase
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Fin

namespace MolevCapelliEvaluationSupport

namespace Chain

open Equiv Equiv.Perm

def Admissible {k : Nat} (π : Perm (Fin (k + 1))) : Prop :=
  ∀ j, j ≤ π j ∨ π j = 0

instance {k : Nat} : DecidablePred (@Admissible k) := fun π => by
  unfold Admissible
  infer_instance

def support {k : Nat} (S : Finset (Fin (k + 1))) : Finset (Fin (k + 1)) :=
  insert 0 S

theorem zero_notMem {k : Nat} {S : Finset (Fin (k + 1))}
    (hS : S ⊆ Finset.Ioi 0) : 0 ∉ S :=
  fun h => (lt_irrefl 0) (Finset.mem_Ioi.mp (hS h))

def order {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) : Fin (S.card + 1) ≃o (support S : Finset _) :=
  (support S).orderIsoOfFin (Finset.card_insert_of_notMem (zero_notMem hS))

theorem order_zero {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) : (order S hS 0 : Fin (k + 1)) = 0 := by
  let e := order S hS
  let z : (support S : Finset _) := ⟨0, Finset.mem_insert_self _ _⟩
  have hz : e 0 ≤ z := by
    calc
      e 0 ≤ e (e.symm z) := e.monotone (Fin.zero_le _)
      _ = z := e.apply_symm_apply z
  exact Fin.le_antisymm (show (e 0 : Fin (k + 1)) ≤ 0 from hz) (Fin.zero_le _)

def cycle {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) : Perm (Fin (k + 1)) :=
  (finRotate (S.card + 1)).extendDomain (order S hS).toEquiv

theorem cycle_at {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) (a : Fin (S.card + 1)) :
    cycle S hS (order S hS a : Fin (k + 1)) =
      (order S hS (finRotate _ a) : Fin (k + 1)) :=
  Perm.extendDomain_apply_image _ _ _

theorem cycle_off {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) {j : Fin (k + 1)} (hj : j ∉ support S) :
    cycle S hS j = j :=
  Perm.extendDomain_apply_not_subtype _ _ hj

theorem cycle_last {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) :
    cycle S hS (order S hS (Fin.last S.card) : Fin (k + 1)) = 0 := by
  rw [cycle_at, finRotate_last, order_zero]

theorem cycle_next {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) (a : Fin S.card) :
    cycle S hS (order S hS a.castSucc : Fin (k + 1)) =
      (order S hS a.succ : Fin (k + 1)) := by
  rw [cycle_at]
  have h : finRotate (S.card + 1) a.castSucc = a.succ := finRotate_of_lt a.isLt
  rw [h]

theorem cycle_admissible {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) : Admissible (cycle S hS) := by
  intro j
  by_cases hj : j ∈ support S
  · let e := order S hS
    obtain ⟨a, ha⟩ := e.surjective ⟨j, hj⟩
    change e a = ⟨j, hj⟩ at ha
    have he : (e a : Fin (k + 1)) = j := congrArg Subtype.val ha
    rw [← he, cycle_at]
    by_cases hl : a = Fin.last S.card
    · exact Or.inr (by rw [hl, finRotate_last, order_zero])
    · exact Or.inl (e.monotone ((lt_finRotate_iff_ne_last a).mpr hl).le)
  · exact Or.inl (le_of_eq (cycle_off S hS hj).symm)

def moved {k : Nat} (π : Perm (Fin (k + 1))) : Finset (Fin (k + 1)) :=
  (Finset.Ioi 0).filter (fun j => π j ≠ j)

theorem moved_subset {k : Nat} (π : Perm (Fin (k + 1))) :
    moved π ⊆ Finset.Ioi 0 :=
  Finset.filter_subset _ _

theorem mem_moved {k : Nat} {π : Perm (Fin (k + 1))} {j : Fin (k + 1)} :
    j ∈ moved π ↔ j ≠ 0 ∧ π j ≠ j := by
  rw [moved, Finset.mem_filter, Finset.mem_Ioi, Fin.pos_iff_ne_zero]

private theorem mem_moved_support {k : Nat} {π : Perm (Fin (k + 1))}
    {j : Fin (k + 1)} : j ∈ support (moved π) ↔ j = 0 ∨ π j ≠ j := by
  rw [support, Finset.mem_insert, mem_moved]
  by_cases h : j = 0 <;> simp [h]

private theorem moved_support_invariant {k : Nat} (π : Perm (Fin (k + 1))) (j : Fin (k + 1)) :
    π j ∈ support (moved π) ↔ j ∈ support (moved π) := by
  simp only [mem_moved_support]
  by_cases hj : π j = j
  · simp [hj]
  · have hπj : π (π j) ≠ π j := fun h => hj (π.injective h)
    simp [hj, hπj]

private theorem eq_rotate_of_strict {k : Nat} (π : Perm (Fin (k + 1)))
    (hπ : ∀ a, a < π a ∨ π a = 0) : π = finRotate (k + 1) := by
  have hnext : ∀ a : Fin (k + 1), a.val < k → (π a).val = a.val + 1 := by
    intro a
    induction a using (measure (fun a : Fin (k + 1) => a.val)).wf.induction with
    | h a ih =>
      intro ha
      let b : Fin (k + 1) := ⟨a.val + 1, by omega⟩
      let y := π.symm b
      have hy : π y = b := π.apply_symm_apply b
      have hyv : (π y).val = a.val + 1 := congrArg Fin.val hy
      have hb : b ≠ 0 := by
        intro he
        have he' : a.val + 1 = 0 := congrArg Fin.val he
        omega
      have hyb : y.val < b.val := by
        rcases hπ y with h | h
        · simpa only [hy, Fin.lt_def] using h
        · exact (hb (hy.symm.trans h)).elim
      change y.val < a.val + 1 at hyb
      have hey : y = a := by
        apply Fin.ext
        by_contra hne
        have hylt : y.val < a.val := by omega
        have hi := ih y (show y.val < a.val from hylt) (hylt.trans ha)
        omega
      rwa [hey] at hyv
  apply Equiv.ext
  intro a
  by_cases h : a = Fin.last k
  · rw [h, finRotate_last]
    rcases hπ (Fin.last k) with hl | hz
    · exact (not_lt_of_ge (Fin.le_last _) hl).elim
    · exact hz
  · exact Fin.ext ((hnext a (Fin.val_lt_last h)).trans (coe_finRotate_of_ne_last h).symm)

theorem cycle_moved {k : Nat} (π : Perm (Fin (k + 1))) (hπ : Admissible π) :
    cycle (moved π) (moved_subset π) = π := by
  let S := moved π
  let e := order S (moved_subset π)
  let τ := π.subtypePerm (moved_support_invariant π)
  let p : Perm (Fin (S.card + 1)) := (e.toEquiv.trans τ).trans e.toEquiv.symm
  have hp (a : Fin (S.card + 1)) : (e (p a) : Fin (k + 1)) = π (e a : Fin (k + 1)) := by
    change (e (e.symm (τ (e a))) : Fin (k + 1)) = π (e a : Fin (k + 1))
    rw [e.apply_symm_apply]
    rfl
  have hstrict : ∀ a, a < p a ∨ p a = 0 := by
    intro a
    have ha := (e a).property
    change (e a : Fin (k + 1)) ∈ support (moved π) at ha
    by_cases hzero : π (e a : Fin (k + 1)) = 0
    · right
      apply e.injective
      apply Subtype.ext
      rw [hp, hzero, order_zero]
    · left
      apply e.lt_iff_lt.mp
      change (e a : Fin (k + 1)) < (e (p a) : Fin (k + 1))
      rw [hp]
      have hle := (hπ _).resolve_right hzero
      apply lt_of_le_of_ne hle
      intro he
      rcases mem_moved_support.mp ha with hz | hm
      · exact hzero (he.symm.trans hz)
      · exact hm he.symm
  have hrotate := eq_rotate_of_strict p hstrict
  apply Equiv.ext
  intro j
  by_cases hj : j ∈ support S
  · obtain ⟨a, ha⟩ := e.surjective ⟨j, hj⟩
    have he : (e a : Fin (k + 1)) = j := congrArg Subtype.val ha
    rw [← he, cycle_at, ← hrotate, hp]
  · rw [cycle_off S _ hj]
    by_contra he
    exact hj (mem_moved_support.mpr (Or.inr (Ne.symm he)))

theorem moved_cycle {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) : moved (cycle S hS) = S := by
  ext j
  rw [mem_moved]
  constructor
  · rintro ⟨hzero, hmove⟩
    by_contra hj
    exact hmove (cycle_off S hS (by simp [support, hzero, hj]))
  · intro hj
    have hzero : j ≠ 0 := (Finset.mem_Ioi.mp (hS hj)).ne'
    refine ⟨hzero, ?_⟩
    let e := order S hS
    have hj' : j ∈ support S := Finset.mem_insert_of_mem hj
    obtain ⟨a, ha⟩ := e.surjective ⟨j, hj'⟩
    have he : (e a : Fin (k + 1)) = j := congrArg Subtype.val ha
    by_cases hl : a = Fin.last S.card
    · rw [← he, hl, cycle_last, ← hl, he]
      exact hzero.symm
    · have hs : (e a : Fin (k + 1)) < (e (finRotate (S.card + 1) a) : Fin (k + 1)) :=
        e.strictMono ((lt_finRotate_iff_ne_last a).mpr hl)
      rw [← he, cycle_at]
      exact hs.ne'

theorem signC_cycle {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) :
    signC (cycle S hS) = (-1 : Complex) ^ S.card := by
  simp [signC, cycle, sign_extendDomain, sign_finRotate]


theorem cycle_empty {k : Nat} :
    cycle (∅ : Finset (Fin (k + 1))) (Finset.empty_subset _) = 1 := by
  simp [cycle, finRotate_one, Equiv.Perm.extendDomain_refl, Perm.one_def]

def equiv {k : Nat} :
    {S : Finset (Fin (k + 1)) // S ⊆ Finset.Ioi 0} ≃
      {π : Perm (Fin (k + 1)) // Admissible π} where
  toFun S := ⟨cycle S.1 S.2, cycle_admissible S.1 S.2⟩
  invFun π := ⟨moved π.1, moved_subset π.1⟩
  left_inv S := Subtype.ext (moved_cycle S.1 S.2)
  right_inv π := Subtype.ext (cycle_moved π.1 π.2)

private theorem sum_reindex {k : Nat} {A : Type*} [AddCommMonoid A]
    (e : Perm (Fin (k + 1)) ≃ Perm (Fin (k + 1)))
    (f : Perm (Fin (k + 1)) → A)
    (g : ∀ S : Finset (Fin (k + 1)), S ⊆ Finset.Ioi 0 → A)
    (hf : ∀ S hS, f (e (cycle S hS)) = g S hS)
    (g' : Finset (Fin (k + 1)) → A)
    (hg : ∀ S hS, g S hS = g' S) :
    ∑ σ ∈ Finset.univ.filter (fun σ => Admissible (e.symm σ)), f σ =
      ∑ S ∈ (Finset.Ioi 0).powerset, g' S := by
  classical
  symm
  refine Finset.sum_bij (fun S hS => e (cycle S (Finset.mem_powerset.mp hS))) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact cycle_admissible S (Finset.mem_powerset.mp hS)
  · intro S hS T hT he
    have h := congrArg moved (e.injective he)
    simpa only [moved_cycle] using h
  · intro σ hσ
    have ha : Admissible (e.symm σ) := (Finset.mem_filter.mp hσ).2
    refine ⟨moved (e.symm σ), Finset.mem_powerset.mpr (moved_subset _), ?_⟩
    rw [cycle_moved _ ha, e.apply_symm_apply]
  · intro S hS
    rw [hf, hg]

theorem sum_signed {k : Nat} {A : Type*} [AddCommMonoid A] [SMul Complex A]
    (f : Perm (Fin (k + 1)) → A) (g : Finset (Fin (k + 1)) → A)
    (h : ∀ S hS, f (cycle S hS) = g S) :
    ∑ π ∈ Finset.univ.filter Admissible, signC π • f π =
      ∑ S ∈ (Finset.Ioi 0).powerset, (-1 : Complex) ^ S.card • g S := by
  classical
  exact sum_reindex (Equiv.refl _) _ (fun S _ => (-1 : Complex) ^ S.card • g S)
    (fun S hS => by rw [Equiv.refl_apply, signC_cycle, h S hS]) _ (fun _ _ => rfl)

private theorem signC_product {k : Nat} (σ τ : Perm (Fin k)) :
    signC (σ * τ) = signC σ * signC τ := by
  simp [signC]

private theorem signC_rotation {k : Nat} :
    signC (finRotate (k + 1)) = (-1 : Complex) ^ k := by
  simp [signC, sign_finRotate]

def fromRight (k : Nat) : Perm (Fin (k + 1)) ≃ Perm (Fin (k + 1)) where
  toFun π := (finRotate (k + 1))⁻¹ * π
  invFun σ := finRotate (k + 1) * σ
  left_inv π := by simp [← mul_assoc]
  right_inv σ := by simp [← mul_assoc]

theorem fromRight_sign {k : Nat} (π : Perm (Fin (k + 1))) :
    signC (fromRight k π) = (-1 : Complex) ^ k * signC π := by
  have h : signC ((finRotate (k + 1))⁻¹) = signC (finRotate (k + 1)) := by
    simp [signC, sign_inv]
  rw [show fromRight k π = (finRotate (k + 1))⁻¹ * π from rfl, signC_product, h,
    signC_rotation]

theorem sum_right_signed {k : Nat} {A : Type*} [AddCommMonoid A] [SMul Complex A]
    (f : Perm (Fin (k + 1)) → A) (g : Finset (Fin (k + 1)) → A)
    (h : ∀ S hS, f (fromRight k (cycle S hS)) = g S) :
    ∑ σ ∈ Finset.univ.filter (fun σ => Admissible ((fromRight k).symm σ)),
      signC σ • f σ =
      ∑ S ∈ (Finset.Ioi 0).powerset, ((-1 : Complex) ^ k * (-1 : Complex) ^ S.card) • g S := by
  classical
  exact sum_reindex (fromRight k) _
    (fun S _ => ((-1 : Complex) ^ k * (-1 : Complex) ^ S.card) • g S)
    (fun S hS => by rw [fromRight_sign, signC_cycle, h S hS]) _ (fun _ _ => rfl)

def fromLeft (k : Nat) : Perm (Fin (k + 1)) ≃ Perm (Fin (k + 1)) where
  toFun π := Fin.revPerm * π * Fin.revPerm
  invFun σ := Fin.revPerm * σ * Fin.revPerm
  left_inv π := by
    ext j
    simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev]
  right_inv σ := by
    ext j
    simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev]

theorem fromLeft_apply {k : Nat} (π : Perm (Fin (k + 1))) (j : Fin (k + 1)) :
    fromLeft k π j = (π j.rev).rev := rfl

theorem fromLeft_sign {k : Nat} (π : Perm (Fin (k + 1))) :
    signC (fromLeft k π) = signC π := by
  have h : (Fin.revPerm : Perm (Fin (k + 1))) * Fin.revPerm = 1 := by
    ext j
    simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev, Perm.one_apply]
  have hs : signC (Fin.revPerm : Perm (Fin (k + 1))) *
      signC (Fin.revPerm : Perm (Fin (k + 1))) = 1 := by
    rw [← signC_product, h]
    simp [signC]
  change signC (Fin.revPerm * π * Fin.revPerm) = signC π
  rw [signC_product, signC_product, mul_comm (signC Fin.revPerm) (signC π), mul_assoc,
    hs, mul_one]

theorem sum_left_signed {k : Nat} {A : Type*} [AddCommMonoid A] [SMul Complex A]
    (f : Perm (Fin (k + 1)) → A) (g : Finset (Fin (k + 1)) → A)
    (h : ∀ S hS, f (fromLeft k (cycle S hS)) = g S) :
    ∑ σ ∈ Finset.univ.filter (fun σ => Admissible ((fromLeft k).symm σ)),
      signC σ • f σ =
      ∑ S ∈ (Finset.Ioi 0).powerset, (-1 : Complex) ^ S.card • g S := by
  classical
  exact sum_reindex (fromLeft k) _ (fun S _ => (-1 : Complex) ^ S.card • g S)
    (fun S hS => by rw [fromLeft_sign, signC_cycle, h S hS]) _ (fun _ _ => rfl)

theorem support_sort {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) : (support S).sort = 0 :: S.sort := by
  rw [support, ← Finset.cons_eq_insert _ _ (zero_notMem hS)]
  exact Finset.sort_cons (· ≤ ·) (fun a _ => Fin.zero_le a) (zero_notMem hS)

theorem ofFn_order {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) :
    (List.ofFn fun a => (order S hS a : Fin (k + 1))) = 0 :: S.sort := by
  rw [← support_sort S hS]
  apply List.ext_getElem
  · simp [support, Finset.card_insert_of_notMem (zero_notMem hS)]
  · intro j h₁ h₂
    rw [List.getElem_ofFn]
    rfl

theorem cycle_images {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) :
    ((0 :: S.sort).map (cycle S hS)) = S.sort ++ [0] := by
  have htail : (List.ofFn fun a : Fin S.card =>
      (order S hS a.succ : Fin (k + 1))) = S.sort := by
    have h := ofFn_order S hS
    rw [List.ofFn_succ, order_zero] at h
    exact (List.cons.inj h).2
  rw [← ofFn_order S hS, List.map_ofFn, List.ofFn_succ_last]
  simp only [Function.comp_apply]
  rw [cycle_last, ← htail]
  congr 1
  exact congrArg List.ofFn (funext (cycle_next S hS))

theorem filter_finRange {k : Nat} (S : Finset (Fin (k + 1))) :
    ((List.finRange (k + 1)).filter fun j => decide (j ∈ S)) = S.sort := by
  let l := (List.finRange (k + 1)).filter fun j => decide (j ∈ S)
  have he : l.toFinset = S := by
    ext j
    simp [l]
  have hn : l.Nodup := (List.nodup_finRange _).filter _
  have hs : l.Pairwise (· ≤ ·) :=
    (List.pairwise_ofFn.mpr fun _ _ h => h.le :
      (List.finRange (k + 1)).Pairwise (· ≤ ·)).filter _
  exact ((List.toFinset_sort (r := (· ≤ ·)) hn).mpr hs).symm.trans
    (congrArg (fun T : Finset _ => T.sort) he)

theorem path_slots {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) :
    ((List.finRange (k + 1)).filter fun j => decide (j ∈ support S)) = 0 :: S.sort := by
  rw [filter_finRange, support_sort S hS]

theorem complement_slots {k : Nat} (S : Finset (Fin (k + 1))) :
    ((List.finRange (k + 1)).filter fun j => decide (j ∉ support S)) =
      (Finset.Ioi 0 \ S).sort := by
  convert filter_finRange (Finset.Ioi 0 \ S) using 2
  funext j
  congr 1
  simp [support, and_comm]


private theorem rotate_value {L : Nat} (a : Fin L) :
    (finRotate L a).val = if a.val + 1 = L then 0 else a.val + 1 := by
  cases L with
  | zero => exact a.elim0
  | succ k =>
    rw [coe_finRotate]
    have h : a = Fin.last k ↔ a.val + 1 = k + 1 := by
      rw [Fin.ext_iff, Fin.val_last]
      omega
    simp only [h]

def rightZero {n : Nat} (i : Fin (n + 1)) : Fin (n + 1 - i.val) :=
  ⟨0, Nat.sub_pos_of_lt i.isLt⟩

theorem right_zero_val {n : Nat} (i : Fin (n + 1)) : (rightZero i).val = 0 := rfl

def rightIndex {n : Nat} (i : Fin (n + 1)) : Fin (n + 1 - i.val) ↪ Fin (n + 1) where
  toFun := rightLeviColumn i
  inj' a b hab := by
    have h := congrArg Fin.val hab
    change i.val + a.val = i.val + b.val at h
    exact Fin.ext (Nat.add_left_cancel h)

theorem right_index_zero {n : Nat} (i : Fin (n + 1)) :
    rightIndex i (rightZero i) = i := by
  apply Fin.ext
  exact Nat.add_zero _

theorem right_index_lt {n : Nat} (i : Fin (n + 1)) {a b : Fin (n + 1 - i.val)} :
    rightIndex i a < rightIndex i b ↔ a < b :=
  Nat.add_lt_add_iff_left

theorem right_map_interval {n : Nat} (i : Fin (n + 1)) :
    (Finset.Ioi (rightZero i)).map (rightIndex i) = Finset.Ioi i := by
  ext a
  simp only [Finset.mem_map, Finset.mem_Ioi]
  constructor
  · rintro ⟨j, hj, rfl⟩
    calc
      i = rightIndex i (rightZero i) := (right_index_zero i).symm
      _ < rightIndex i j := (right_index_lt i).mpr hj
  · intro ha
    have hi : i.val < a.val := ha
    let j : Fin (n + 1 - i.val) := ⟨a.val - i.val, by have := a.isLt; omega⟩
    refine ⟨j, ?_, ?_⟩
    · change 0 < a.val - i.val
      omega
    · apply Fin.ext
      change i.val + (a.val - i.val) = a.val
      omega

theorem right_map_sort {n : Nat} (i : Fin (n + 1)) (S : Finset (Fin (n + 1 - i.val))) :
    S.sort.map (rightIndex i) = (S.map (rightIndex i)).sort := by
  have h : StrictMono (rightIndex i) := fun _ _ h => (right_index_lt i).mpr h
  exact StrictMonoOn.map_finsetSort (rightIndex i) S (h.strictMonoOn (S : Set _))

theorem right_row_rotate {n : Nat} (i : Fin (n + 1)) (a : Fin (n + 1 - i.val)) :
    rightRow i a =
      if finRotate _ a = rightZero i then Fin.last (n + 1)
      else (rightIndex i (finRotate _ a)).castSucc := by
  have hv := rotate_value a
  have ha := a.isLt
  have hi := i.isLt
  by_cases h : a.val + 1 = n + 1 - i.val
  · have hz : finRotate _ a = rightZero i := by
      apply Fin.ext
      change (finRotate _ a).val = 0
      simpa only [ite_eq_left h] using hv
    rw [ite_eq_left hz]
    apply Fin.ext
    change i.val + a.val + 1 = n + 1
    omega
  · rw [ite_eq_right (fun he => by
      have hz : (finRotate _ a).val = 0 := congrArg Fin.val he
      rw [ite_eq_right h, hz] at hv
      omega)]
    apply Fin.ext
    change i.val + a.val + 1 = i.val + (finRotate _ a).val
    rw [hv, ite_eq_right h, Nat.add_assoc]

theorem right_diagonal_iff {n : Nat} (i : Fin (n + 1))
    (σ : Perm (Fin (n + 1 - i.val))) (j : Fin (n + 1 - i.val)) :
    rightRow i (σ j) = (rightLeviColumn i j).castSucc ↔
      j ≠ rightZero i ∧ finRotate _ (σ j) = j := by
  rw [right_row_rotate]
  change (if finRotate _ (σ j) = rightZero i then Fin.last (n + 1)
      else (rightIndex i (finRotate _ (σ j))).castSucc) = (rightIndex i j).castSucc ↔ _
  by_cases hz : finRotate _ (σ j) = rightZero i
  · rw [ite_eq_left hz, hz]
    simp only [Ne.symm (Fin.castSucc_ne_last (rightIndex i j)), false_iff]
    exact fun ⟨hn, h⟩ => hn h.symm
  · rw [ite_eq_right hz, Fin.castSucc_inj, (rightIndex i).injective.eq_iff]
    exact ⟨fun h => ⟨h ▸ hz, h⟩, And.right⟩

theorem right_bad_slot {n : Nat} (i : Fin (n + 1))
    (σ : Perm (Fin (n + 1 - i.val))) (j : Fin (n + 1 - i.val))
    (hl : finRotate _ (σ j) < j) (hz : finRotate _ (σ j) ≠ rightZero i) :
    ∃ a : Fin (n + 1), a < rightLeviColumn i j ∧ rightRow i (σ j) = a.castSucc := by
  refine ⟨rightIndex i (finRotate _ (σ j)), (right_index_lt i).mpr hl, ?_⟩
  rw [right_row_rotate, ite_eq_right hz]

def leftIndex {n : Nat} (i : Fin (n + 1)) : Fin (i.val + 1) ↪ Fin (n + 1) where
  toFun j := ⟨j.rev.val, by have hj := j.rev.isLt; have hi := i.isLt; omega⟩
  inj' a b hab := by
    have h : a.rev.val = b.rev.val := congrArg (fun j : Fin (n + 1) => j.val) hab
    exact Fin.rev_injective (Fin.ext h)

theorem left_index_zero {n : Nat} (i : Fin (n + 1)) : leftIndex i 0 = i := by
  apply Fin.ext
  exact Fin.val_rev_zero

theorem left_index_lt {n : Nat} (i : Fin (n + 1)) {a b : Fin (i.val + 1)} :
    leftIndex i a < leftIndex i b ↔ b < a :=
  Fin.rev_lt_rev

theorem left_map_interval {n : Nat} (i : Fin (n + 1)) :
    (Finset.Ioi 0).map (leftIndex i) = Finset.Iio i := by
  ext a
  simp only [Finset.mem_map, Finset.mem_Ioi, Finset.mem_Iio]
  constructor
  · rintro ⟨j, hj, rfl⟩
    calc
      leftIndex i j < leftIndex i 0 := (left_index_lt i).mpr hj
      _ = i := left_index_zero i
  · intro ha
    have hav : a.val < i.val := ha
    let b : Fin (i.val + 1) := ⟨a.val, by omega⟩
    have hb : leftIndex i b.rev = a := by
      apply Fin.ext
      change b.rev.rev.val = b.val
      rw [Fin.rev_rev]
    have hh : leftIndex i b.rev < leftIndex i 0 := by
      rw [hb, left_index_zero]
      exact ha
    exact ⟨b.rev, (left_index_lt i).mp hh, hb⟩

theorem left_map_sort {n : Nat} (i : Fin (n + 1)) (S : Finset (Fin (i.val + 1))) :
    S.sort.map (leftIndex i) = (S.map (leftIndex i)).sort.reverse := by
  let l := (S.sort.map (leftIndex i)).reverse
  have he : l.toFinset = S.map (leftIndex i) := by
    ext a
    simp [l, Finset.mem_map]
  have hn : l.Nodup :=
    List.nodup_reverse.mpr ((Finset.sort_nodup S (· ≤ ·)).map (leftIndex i).injective)
  have hs : l.Pairwise (· ≤ ·) := by
    change (S.sort.map (leftIndex i)).reverse.Pairwise (· ≤ ·)
    rw [List.pairwise_reverse, List.pairwise_map]
    exact (S.pairwise_sort (· ≤ ·)).imp fun {a b} hab =>
      le_of_not_gt (fun h => (not_lt_of_ge hab) ((left_index_lt i).mp h))
  have hm := ((List.toFinset_sort (r := (· ≤ ·)) hn).mpr hs).symm.trans
    (congrArg (fun T : Finset _ => T.sort) he)
  rw [← hm]
  exact (List.reverse_reverse _).symm

theorem left_row_rev {n : Nat} (i : Fin (n + 1)) (j : Fin (i.val + 1)) :
    leftRow i j.rev = (leftIndex i j).castSucc :=
  rfl

theorem left_column_conj {n : Nat} (i : Fin (n + 1))
    (σ : Perm (Fin (i.val + 1))) (j : Fin (i.val + 1)) :
    leftColumn i (σ j.rev) =
      if (σ j.rev).rev = 0 then Fin.last (n + 1)
      else (leftIndex i (σ j.rev).rev).castSucc := by
  have ha : (σ j.rev).rev = 0 ↔ (σ j.rev) = Fin.last i.val := by
    rw [Fin.rev_eq_iff, Fin.rev_zero]
  have hb : (σ j.rev).val < i.val ↔ (σ j.rev).rev ≠ 0 := by
    simp only [Ne, ha]
    exact Fin.lt_last_iff_ne_last
  unfold leftColumn
  by_cases h : (σ j.rev).rev = 0
  · rw [ite_eq_left h, ite_eq_right (fun hlt => (hb.mp hlt) h)]
  · rw [ite_eq_right h, ite_eq_left (hb.mpr h), ← left_row_rev, Fin.rev_rev]

theorem left_diagonal_iff {n : Nat} (i : Fin (n + 1))
    (σ : Perm (Fin (i.val + 1))) (j : Fin (i.val + 1)) :
    leftRow i j.rev = leftColumn i (σ j.rev) ↔
      j ≠ 0 ∧ (σ j.rev).rev = j := by
  rw [left_row_rev, left_column_conj]
  by_cases hz : (σ j.rev).rev = 0
  · rw [ite_eq_left hz, hz]
    simp only [Fin.castSucc_ne_last, false_iff]
    exact fun ⟨hn, h⟩ => hn h.symm
  · rw [ite_eq_right hz, Fin.castSucc_inj, (leftIndex i).injective.eq_iff, eq_comm]
    exact ⟨fun h => ⟨h ▸ hz, h⟩, And.right⟩

theorem left_bad_slot {n : Nat} (i : Fin (n + 1))
    (σ : Perm (Fin (i.val + 1))) (j : Fin (i.val + 1))
    (hl : (σ j.rev).rev < j) (hz : (σ j.rev).rev ≠ 0) :
    ∃ b : Fin (n + 1), leftIndex i j < b ∧ leftColumn i (σ j.rev) = b.castSucc := by
  refine ⟨leftIndex i (σ j.rev).rev, (left_index_lt i).mpr hl, ?_⟩
  rw [left_column_conj, ite_eq_right hz]


theorem right_complement_sort {n : Nat} (i : Fin (n + 1))
    (S : Finset (Fin (n + 1 - i.val))) :
    ((Finset.Ioi (rightZero i) \ S).sort).map (rightIndex i) =
      (Finset.Ioi i \ S.map (rightIndex i)).sort := by
  rw [right_map_sort, Finset.map_sdiff, right_map_interval]

theorem left_complement_sort {n : Nat} (i : Fin (n + 1))
    (S : Finset (Fin (i.val + 1))) :
    ((Finset.Ioi 0 \ S).sort).map (leftIndex i) =
      (Finset.Iio i \ S.map (leftIndex i)).sort.reverse := by
  rw [left_map_sort, Finset.map_sdiff, left_map_interval]

theorem sum_mapped_powerset {α β A : Type*} [AddCommMonoid A] [DecidableEq α]
    [DecidableEq β] (f : α ↪ β) (t : Finset α) (g : Finset β → A) :
    ∑ S ∈ t.powerset, g (S.map f) = ∑ T ∈ (t.map f).powerset, g T := by
  refine Finset.sum_bij (fun S _ => S.map f) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hS
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hS))
  · intro S _ T _ he
    exact Finset.Subset.antisymm (Finset.map_subset_map.mp he.le)
      (Finset.map_subset_map.mp he.ge)
  · intro T hT
    let S := t.filter (fun a => f a ∈ T)
    refine ⟨S, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext b
    simp only [S, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩
      exact ha
    · intro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp hT hb)
      exact ⟨a, ⟨ha, hb⟩, rfl⟩

theorem ofFn_reverse {L : Nat} {A : Type*} (f : Fin L → A) :
    (List.ofFn f).reverse = List.ofFn (fun j => f j.rev) := by
  apply List.ext_getElem
  · simp
  · intro j _ _
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
    apply congrArg f
    apply Fin.ext
    simp only [List.length_ofFn, Fin.val_rev]
    omega

theorem left_sign_with_complement {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) :
    signC (fromLeft k (cycle S hS)) *
      (-1 : Complex) ^ (Finset.Ioi 0 \ S).card = (-1 : Complex) ^ k := by
  have hc : (Finset.Ioi (0 : Fin (k + 1))).card = k := by simp
  have hcard : S.card ≤ k := (Finset.card_le_card hS).trans_eq hc
  rw [fromLeft_sign, signC_cycle, ← pow_add, Finset.card_sdiff_of_subset hS, hc,
    Nat.add_sub_of_le hcard]

theorem right_sign_with_complement {k : Nat} (S : Finset (Fin (k + 1)))
    (hS : S ⊆ Finset.Ioi 0) :
    signC (fromRight k (cycle S hS)) *
      (-1 : Complex) ^ (Finset.Ioi 0 \ S).card = 1 := by
  have h := left_sign_with_complement S hS
  rw [fromLeft_sign] at h
  rw [fromRight_sign, mul_assoc, h, ← pow_add, (Even.add_self k).neg_one_pow]

def cycleAtZero {L : Nat} (z : Fin L) (hz : z.val = 0) (S : Finset (Fin L))
    (hS : S ⊆ Finset.Ioi z) : Perm (Fin L) := by
  cases L with
  | zero => exact z.elim0
  | succ k =>
    have he : z = 0 := Fin.ext hz
    subst z
    exact cycle S hS

theorem sum_right_signed_at_zero {L : Nat} {A : Type*} [AddCommMonoid A]
    [SMul Complex A] (z : Fin L) (hz : z.val = 0)
    (f : Perm (Fin L) → A) (g : Finset (Fin L) → A)
    (h : ∀ S hS, f ((finRotate L)⁻¹ * cycleAtZero z hz S hS) = g S) :
    ∑ σ ∈ Finset.univ.filter (fun σ => ∀ j, j ≤ finRotate L (σ j) ∨ finRotate L (σ j) = z),
      signC σ • f σ =
      ∑ S ∈ (Finset.Ioi z).powerset,
        ((-1 : Complex) ^ (L - 1) * (-1 : Complex) ^ S.card) • g S := by
  cases L with
  | zero => exact z.elim0
  | succ k =>
    have he : z = 0 := Fin.ext hz
    subst z
    exact sum_right_signed f g h


theorem path_slots_at_zero {L : Nat} (z : Fin L) (hz : z.val = 0)
    (S : Finset (Fin L)) (hS : S ⊆ Finset.Ioi z) :
    ((List.finRange L).filter fun j => decide (j ∈ insert z S)) = z :: S.sort := by
  cases L with
  | zero => exact z.elim0
  | succ k =>
    have he : z = 0 := Fin.ext hz
    subst z
    exact path_slots S hS

theorem complement_slots_at_zero {L : Nat} (z : Fin L) (hz : z.val = 0)
    (S : Finset (Fin L)) :
    ((List.finRange L).filter fun j => decide (j ∉ insert z S)) =
      (Finset.Ioi z \ S).sort := by
  cases L with
  | zero => exact z.elim0
  | succ k =>
    have he : z = 0 := Fin.ext hz
    subst z
    exact complement_slots S

theorem cycle_images_at_zero {L : Nat} (z : Fin L) (hz : z.val = 0)
    (S : Finset (Fin L)) (hS : S ⊆ Finset.Ioi z) :
    ((z :: S.sort).map (cycleAtZero z hz S hS)) = S.sort ++ [z] := by
  cases L with
  | zero => exact z.elim0
  | succ k =>
    have he : z = 0 := Fin.ext hz
    subst z
    exact cycle_images S hS

theorem cycle_off_at_zero {L : Nat} (z : Fin L) (hz : z.val = 0)
    (S : Finset (Fin L)) (hS : S ⊆ Finset.Ioi z) {j : Fin L} (hj : j ∉ insert z S) :
    cycleAtZero z hz S hS j = j := by
  cases L with
  | zero => exact z.elim0
  | succ k =>
    have he : z = 0 := Fin.ext hz
    subst z
    exact cycle_off S hS hj

private theorem map_path_end {L : Nat} {A : Type*} (z : Fin L)
    (S : Finset (Fin L)) (hS : S ⊆ Finset.Ioi z) (f : Fin L → A) (last : A) :
    ((S.sort ++ [z]).map fun j => if j = z then last else f j) = S.sort.map f ++ [last] := by
  rw [List.map_append, List.map_singleton, ite_eq_left rfl]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [ite_eq_right (ne_of_gt (Finset.mem_Ioi.mp (hS ((Finset.mem_sort _).mp hj))))]

private theorem map_ordered_pairs {α β γ : Type*} (l : List α)
    (f : α → β) (g : α → γ) :
    (l.map fun a => (f a, g a)) = (l.map f).zipWith Prod.mk (l.map g) := by
  rw [List.zipWith_map, List.zipWith_self]

private theorem rotate_mul_inverse {L : Nat} (π : Perm (Fin L)) (j : Fin L) :
    finRotate L (((finRotate L)⁻¹ * π) j) = π j := by
  rw [Perm.mul_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]

theorem right_path_pairs {n : Nat} (i : Fin (n + 1))
    (S : Finset (Fin (n + 1 - i.val))) (hS : S ⊆ Finset.Ioi (rightZero i)) :
    let L := n + 1 - i.val
    let σ := (finRotate L)⁻¹ * cycleAtZero (rightZero i) (right_zero_val i) S hS
    let T := S.map (rightIndex i)
    (((List.finRange L).filter fun j => decide (j ∈ insert (rightZero i) S)).map
      fun j => (rightRow i (σ j), (rightLeviColumn i j).castSucc)) =
      ((T.sort.map Fin.castSucc ++ [Fin.last (n + 1)]).zipWith Prod.mk
        ((i :: T.sort).map Fin.castSucc)) := by
  dsimp only
  rw [path_slots_at_zero _ (right_zero_val i) _ hS, map_ordered_pairs]
  congr 1
  · let f : Fin (n + 1 - i.val) → Fin (n + 2) := fun j => (rightIndex i j).castSucc
    let e : Fin (n + 1 - i.val) → Fin (n + 2) :=
      fun j => if j = rightZero i then Fin.last (n + 1) else f j
    let π := cycleAtZero (rightZero i) (right_zero_val i) S hS
    have he : ∀ j, rightRow i (((finRotate (n + 1 - i.val))⁻¹ * π) j) =
        e (π j) := by
      intro j
      rw [right_row_rotate, rotate_mul_inverse]
    change ((rightZero i :: S.sort).map
      (fun j => rightRow i (((finRotate (n + 1 - i.val))⁻¹ * π) j))) = _
    simp only [he]
    change ((rightZero i :: S.sort).map (e ∘ π)) = _
    have himages : (rightZero i :: S.sort (· ≤ ·)).map π =
        S.sort (· ≤ ·) ++ [rightZero i] :=
      cycle_images_at_zero _ (right_zero_val i) S hS
    rw [← List.map_map, himages, map_path_end (rightZero i) S hS f]
    change (S.sort.map (Fin.castSucc ∘ rightIndex i)) ++ _ = _
    rw [← List.map_map, right_map_sort]
  · change ((rightZero i :: S.sort).map (Fin.castSucc ∘ rightIndex i)) = _
    rw [← List.map_map, List.map_cons, right_index_zero, right_map_sort]

theorem left_path_pairs {n : Nat} (i : Fin (n + 1))
    (S : Finset (Fin (i.val + 1))) (hS : S ⊆ Finset.Ioi 0) :
    let σ := fromLeft i.val (cycle S hS)
    let T := S.map (leftIndex i)
    (((List.finRange (i.val + 1)).filter fun j => decide (j ∈ insert 0 S)).map
      fun j => (leftRow i j.rev, leftColumn i (σ j.rev))) =
      (((i :: T.sort.reverse).map Fin.castSucc).zipWith Prod.mk
        (T.sort.reverse.map Fin.castSucc ++ [Fin.last (n + 1)])) := by
  dsimp only
  rw [show insert 0 S = support S from rfl, path_slots S hS, map_ordered_pairs]
  congr 1
  · simp only [left_row_rev]
    change ((0 :: S.sort).map (Fin.castSucc ∘ leftIndex i)) = _
    rw [← List.map_map, List.map_cons, left_index_zero, left_map_sort]
  · let f : Fin (i.val + 1) → Fin (n + 2) := fun j => (leftIndex i j).castSucc
    let e : Fin (i.val + 1) → Fin (n + 2) :=
      fun j => if j = 0 then Fin.last (n + 1) else f j
    have he : ∀ j, leftColumn i (fromLeft i.val (cycle S hS) j.rev) = e (cycle S hS j) := by
      intro j
      rw [left_column_conj, fromLeft_apply, Fin.rev_rev, Fin.rev_rev]
    simp only [he]
    change ((0 :: S.sort).map (e ∘ cycle S hS)) = _
    rw [← List.map_map, cycle_images, map_path_end 0 S hS f]
    change (S.sort.map (Fin.castSucc ∘ leftIndex i)) ++ _ = _
    rw [← List.map_map, left_map_sort]


theorem right_sign_with_complement_at_zero {L : Nat}
    (z : Fin L) (hz : z.val = 0) (S : Finset (Fin L)) (hS : S ⊆ Finset.Ioi z) :
    signC ((finRotate L)⁻¹ * cycleAtZero z hz S hS) *
      (-1 : Complex) ^ (Finset.Ioi z \ S).card = 1 := by
  cases L with
  | zero => exact z.elim0
  | succ k =>
    have he : z = 0 := Fin.ext hz
    subst z
    exact right_sign_with_complement S hS

theorem cycle_mem_insert_at_zero {L : Nat} (z : Fin L) (hz : z.val = 0)
    (S : Finset (Fin L)) (hS : S ⊆ Finset.Ioi z) {j : Fin L} :
    cycleAtZero z hz S hS j ∈ insert z S ↔ j ∈ insert z S := by
  let π := cycleAtZero z hz S hS
  change π j ∈ insert z S ↔ j ∈ insert z S
  by_cases hj : j ∈ insert z S
  · simp only [hj, iff_true]
    by_contra h
    have hf : π (π j) = π j := cycle_off_at_zero z hz S hS h
    exact h ((π.injective hf).symm ▸ hj)
  · rw [show π j = j from cycle_off_at_zero z hz S hS hj]

end Chain

end MolevCapelliEvaluationSupport

#print axioms MolevCapelliEvaluationSupport.Chain.equiv
#print axioms MolevCapelliEvaluationSupport.Chain.sum_right_signed_at_zero
#print axioms MolevCapelliEvaluationSupport.Chain.sum_left_signed
#print axioms MolevCapelliEvaluationSupport.Chain.sum_mapped_powerset
#print axioms MolevCapelliEvaluationSupport.Chain.right_path_pairs
#print axioms MolevCapelliEvaluationSupport.Chain.left_path_pairs
#print axioms MolevCapelliEvaluationSupport.Chain.right_sign_with_complement_at_zero
#print axioms MolevCapelliEvaluationSupport.Chain.left_sign_with_complement
