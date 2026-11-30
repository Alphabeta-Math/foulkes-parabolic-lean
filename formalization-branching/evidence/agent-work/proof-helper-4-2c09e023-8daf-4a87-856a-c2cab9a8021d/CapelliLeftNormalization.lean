import CapelliEvaluationBase
import TauCeti.Algebra.Lie.Matrix.Single
import Mathlib.GroupTheory.Perm.List

namespace MolevCapelliEvaluationSupport

attribute [local instance 100] LieRing.ofAssociativeRing
open Module.End

section DescendingCycle

private theorem descending_get {α : Type*} [LinearOrder α] {l : List α}
    (hd : l.Pairwise (· > ·)) {a b : Nat} (ha : a < l.length) (hb : b < l.length) :
    l[a] < l[b] ↔ b < a := by
  have hlt := List.pairwise_iff_getElem.mp hd
  constructor
  · intro h
    rcases lt_trichotomy a b with h' | rfl | h'
    · exact (h.not_gt (hlt _ _ ha hb h')).elim
    · exact (lt_irrefl _ h).elim
    · exact h'
  · exact fun h => hlt _ _ hb ha h

private theorem active_image_iff {α : Type*} (p : Equiv.Perm α) (top a : α) :
    (p a = top ∨ p (p a) ≠ p a) ↔ (a = top ∨ p a ≠ a) := by
  by_cases ha : p a = a
  · rw [ha]
    tauto
  · have hp : p (p a) ≠ p a := fun h => ha (p.injective h)
    simp [ha, hp]

/-- A permutation that only rises into the top is determined by its moved
points. This is its cycle written in decreasing order. -/
private theorem eq_formPerm_of_descending {α : Type*} [LinearOrder α] (p : Equiv.Perm α)
    (top : α) (tail : List α)
    (hd : (top :: tail).Pairwise (· > ·))
    (hl : ∀ a, a ∈ top :: tail ↔ a = top ∨ p a ≠ a)
    (hu : ∀ a, a < p a → p a = top) :
    p = (top :: tail).formPerm := by
  let l := top :: tail
  have hn : l.Nodup := hd.imp fun h => ne_of_gt h
  have hlength : 0 < l.length := by simp [l]
  have hhead : l[0] = top := rfl
  have hclosed (a : α) : p a ∈ l ↔ a ∈ l := by
    change p a ∈ top :: tail ↔ a ∈ top :: tail
    rw [hl, hl, active_image_iff]
  have hlast : p l[l.length - 1] = top := by
    have hm : p l[l.length - 1] ∈ l := (hclosed _).mpr (List.getElem_mem _)
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
    by_cases hs : l.length = 1
    · have hj' : j = 0 := by omega
      subst j
      exact he.symm.trans hhead
    · have hnotlt : ¬ p l[l.length - 1] < l[l.length - 1] := by
        rw [← he, descending_get (l := l) hd]
        omega
      have hdif : l[l.length - 1] < l[0] := (descending_get (l := l) hd _ _).mpr (by omega)
      have hmem : l[l.length - 1] ∈ l := List.getElem_mem _
      have hne := ((hl _).mp hmem).resolve_left (ne_of_lt (hdif.trans_eq hhead))
      exact hu _ (lt_of_le_of_ne (le_of_not_gt hnotlt) (Ne.symm hne))
  have hi (m : Nat) : ∀ (k : Nat) (hk : k < l.length), l.length - k = m →
      p l[k] = l.formPerm l[k] := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk hm
      by_cases hnext : k + 1 < l.length
      · have hnotTop : p l[k] ≠ top := by
          intro ht
          have hdif : l[l.length - 1] < l[k] :=
            (descending_get (l := l) hd _ _).mpr (by omega)
          exact (ne_of_lt hdif) (p.injective (hlast.trans ht.symm))
        have hnotFixed : p l[k] ≠ l[k] := by
          have hmem : l[k] ∈ l := List.getElem_mem _
          have he := (hl _).mp hmem
          exact fun h => hnotTop (h.trans (he.resolve_right (not_not_intro h)))
        have hdown : p l[k] < l[k] :=
          lt_of_le_of_ne (le_of_not_gt fun h => hnotTop (hu _ h)) hnotFixed
        obtain ⟨j, hj, he⟩ := List.getElem_of_mem ((hclosed _).mpr (List.getElem_mem hk))
        have hkj : k < j := (descending_get (l := l) hd hj hk).mp (he.trans_lt hdown)
        rw [List.formPerm_apply_lt_getElem l hn k hnext]
        by_cases heq : j = k + 1
        · subst j
          exact he.symm
        · have hprev : k < j - 1 := by omega
          have hstep : j - 1 + 1 < l.length := by omega
          have hother := ih (l.length - (j - 1)) (by omega) (j - 1) (by omega) rfl
          rw [List.formPerm_apply_lt_getElem l hn _ hstep] at hother
          have hother' : p l[j - 1] = l[j] := by
            simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using hother
          have hdif : l[j - 1] < l[k] := (descending_get (l := l) hd _ _).mpr hprev
          exact ((ne_of_lt hdif) (p.injective (hother'.trans he))).elim
      · have hsum : k + 1 = l.length := by omega
        have hmod : (k + 1) % l.length = 0 := by rw [hsum, Nat.mod_self]
        have hkLast : k = l.length - 1 := by omega
        have hform : l.formPerm l[k] = top := by
          rw [List.formPerm_apply_getElem l hn k hk]
          simpa only [hmod] using hhead
        rw [hform]
        simpa only [hkLast] using hlast
  ext a
  by_cases ha : a ∈ l
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    exact hi _ k hk rfl
  · rw [List.formPerm_apply_of_notMem ha]
    exact not_not.mp (fun h => ha ((hl _).mpr (Or.inr h)))

end DescendingCycle

section
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]

private abbrev LeftSlot (i : Fin (n + 1)) := Fin (i.val + 1)

private def leftLevi (i : Fin (n + 1)) (j : LeftSlot i) : Fin (n + 1) :=
  ⟨j.val, j.isLt.trans_le (Nat.succ_le_of_lt i.isLt)⟩

private def cutSlot (i : Fin (n + 1)) : LeftSlot i := Fin.last i.val

private theorem leftLevi_cut (i : Fin (n + 1)) : leftLevi i (cutSlot i) = i := by
  rfl

private theorem leftLevi_lt {i : Fin (n + 1)} {a b : LeftSlot i} :
    leftLevi i a < leftLevi i b ↔ a < b := Iff.rfl

private theorem leftRow_axis (i : Fin (n + 1)) (j : LeftSlot i) :
    leftRow i j = (leftLevi i j).castSucc := rfl

private theorem lt_cut_of_ne {i : Fin (n + 1)} {j : LeftSlot i} (h : j ≠ cutSlot i) :
    j < cutSlot i := lt_of_le_of_ne (Fin.le_last j) h

private theorem leftColumn_prefix {i : Fin (n + 1)} {j : LeftSlot i} (h : j ≠ cutSlot i) :
    leftColumn i j = leftRow i j := by
  exact ite_eq_left (lt_cut_of_ne h)

private theorem leftColumn_cut (i : Fin (n + 1)) :
    leftColumn i (cutSlot i) = Fin.last (n + 1) := ite_eq_right (Nat.lt_irrefl _)

private theorem leftRow_injective (i : Fin (n + 1)) : Function.Injective (leftRow i) := by
  intro a b h
  have hh := congrArg (fun j : Fin (n + 2) => j.val) h
  exact Fin.ext hh

private theorem leftRow_ne_leftColumn {i : Fin (n + 1)} {a b : LeftSlot i} (h : a ≠ b) :
    leftRow i a ≠ leftColumn i b := by
  by_cases hb : b = cutSlot i
  · rw [hb, leftColumn_cut, leftRow_axis]
    exact Fin.castSucc_ne_last _
  · rw [leftColumn_prefix hb]
    exact fun hab => h (leftRow_injective i hab)

private def leftSlots (i : Fin (n + 1)) : List (LeftSlot i) :=
  (List.finRange (i.val + 1)).reverse

private theorem leftSlots_decreasing (i : Fin (n + 1)) :
    (leftSlots i).Pairwise (· > ·) := by
  unfold leftSlots
  rw [List.pairwise_reverse, List.pairwise_iff_getElem]
  intro a b ha hb hab
  simpa only [List.getElem_finRange, Fin.lt_def, Fin.val_cast] using hab

private theorem mem_leftSlots {i : Fin (n + 1)} (a : LeftSlot i) :
    a ∈ leftSlots i := List.mem_reverse.mpr (List.mem_finRange a)

private noncomputable def leftEntry (D : MatrixAction n V) (i : Fin (n + 1))
    (u : Complex) (σ : Equiv.Perm (LeftSlot i)) (a : LeftSlot i) :
    Module.End Complex V :=
  entry D (leftRow i a) (leftColumn i (σ a)) (u - (a.val : Complex))

private theorem leftEntry_offdiag (D : MatrixAction n V) {i : Fin (n + 1)}
    (u : Complex) {σ : Equiv.Perm (LeftSlot i)} {a : LeftSlot i}
    (ha : ¬ (σ a = a ∧ a ≠ cutSlot i)) :
    leftEntry D i u σ a = root D (leftRow i a) (leftColumn i (σ a)) := by
  have hne : leftRow i a ≠ leftColumn i (σ a) := by
    by_cases h : σ a = a
    · have hc : a = cutSlot i := not_not.mp fun hc => ha ⟨h, hc⟩
      rw [h, hc, leftColumn_cut, leftRow_axis]
      exact Fin.castSucc_ne_last _
    · exact leftRow_ne_leftColumn (Ne.symm h)
  simp [leftEntry, entry, hne]

private theorem diagonal_commute_leftEntry (D : MatrixAction n V)
    {i : Fin (n + 1)} (u : Complex) {σ : Equiv.Perm (LeftSlot i)} {a b : LeftSlot i}
    (ha : σ a = a ∧ a ≠ cutSlot i) (hb : ¬ (σ b = b ∧ b ≠ cutSlot i)) :
    Commute (leftEntry D i u σ a) (leftEntry D i u σ b) := by
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have hba : leftColumn i (σ b) ≠ leftRow i a :=
    (leftRow_ne_leftColumn (fun h => hab (σ.injective (ha.1.trans h)))).symm
  rw [leftEntry_offdiag D u hb]
  have he : leftEntry D i u σ a =
      root D (leftRow i a) (leftRow i a) + (u - (a.val : Complex)) • 1 := by
    simp [leftEntry, entry, ha.1, leftColumn_prefix ha.2]
  rw [he]
  refine Commute.add_left ?_ ((Commute.one_left _).smul_left _)
  apply sub_eq_zero.mp
  have h := D.map_lie (Matrix.single (leftRow i a) (leftRow i a) (1 : Complex))
    (Matrix.single (leftRow i b) (leftColumn i (σ b)) 1)
  change D _ = root D (leftRow i a) (leftRow i a) * root D (leftRow i b) (leftColumn i (σ b)) -
    root D (leftRow i b) (leftColumn i (σ b)) * root D (leftRow i a) (leftRow i a) at h
  have hne : leftRow i a ≠ leftRow i b := fun h => hab (leftRow_injective i h)
  rw [Matrix.lie_single_single] at h
  simpa [hne, hba] using h.symm

private theorem leftWord_eq_rowWord (D : MatrixAction n V) {i : Fin (n + 1)}
    (u : Complex) (σ : Equiv.Perm (LeftSlot i)) (l : List (LeftSlot i)) :
    (l.map (leftEntry D i u σ)).prod =
      rowWord D (l.map fun a => (leftLevi i a, leftColumn i (σ a), u - (a.val : Complex))) := by
  simp only [rowWord, List.map_map, Function.comp_def]
  rfl

private theorem leftWord_zero_of_up (D : MatrixAction n V) {i : Fin (n + 1)}
    (u : Complex) (σ : Equiv.Perm (LeftSlot i)) (w : V)
    (hw : ∀ a b : Fin (n + 1), a < b → b < i → root D a.castSucc b.castSucc w = 0)
    (j : LeftSlot i) (hup : j < σ j) (hcut : σ j ≠ cutSlot i)
    (l : List (LeftSlot i)) (hl : l.Pairwise (· > ·)) (hj : j ∈ l) :
    (l.map (leftEntry D i u σ)).prod w = 0 := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [leftEntry_offdiag D u (fun h => (ne_of_gt hup) h.1), leftColumn_prefix hcut,
        leftRow_axis, leftRow_axis, leftWord_eq_rowWord]
      refine positive_through_row_word D w (leftLevi i (σ j)) (fun b hb => hw b _ hb ?_)
        _ ?_ (leftLevi i j) (leftLevi_lt.mpr hup)
      · simpa only [leftLevi_cut] using (leftLevi_lt.mpr (lt_cut_of_ne hcut))
      · intro e he
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
        exact leftLevi_lt.mpr (((List.pairwise_cons.mp hl).1 b hb).trans hup)
    · rw [ih (List.pairwise_cons.mp hl).2 hj, map_zero]

private def leftGood {i : Fin (n + 1)} (σ : Equiv.Perm (LeftSlot i)) : Prop :=
  ∀ a, a < σ a → σ a = cutSlot i

private noncomputable def leftKept {i : Fin (n + 1)} (σ : Equiv.Perm (LeftSlot i)) :
    List (LeftSlot i) := by
  classical exact (leftSlots i).filter fun a => decide (σ a = a ∧ a ≠ cutSlot i)

private noncomputable def leftEdges {i : Fin (n + 1)} (σ : Equiv.Perm (LeftSlot i)) :
    List (Fin (n + 2) × Fin (n + 2)) := by
  classical
  exact ((leftSlots i).filter fun a => !decide (σ a = a ∧ a ≠ cutSlot i)).map
    fun a => (leftRow i a, leftColumn i (σ a))

private theorem lowered_prefix (D : MatrixAction n V) (μ : Fin (n + 1) → Int)
    (v : V) (hv : LeviHighest D μ v) (i : Fin (n + 1)) :
    (∀ a < i, root D a.castSucc a.castSucc (lowerer D i v) =
      (μ a : Complex) • lowerer D i v) ∧
    (∀ a b : Fin (n + 1), a < b → b < i →
      root D a.castSucc b.castSucc (lowerer D i v) = 0) := by
  constructor
  · intro a ha
    rw [← mul_apply_eq_comp, (commute_lowerer_with_prefix D i a a ha ha).eq,
      mul_apply_eq_comp, hv.1 a, map_smul]
  · intro a b hab hb
    rw [← mul_apply_eq_comp, (commute_lowerer_with_prefix D i a b (hab.trans hb) hb).eq,
      mul_apply_eq_comp, hv.2 a b hab, map_zero]

private noncomputable def leftShiftScalar (μ : Fin (n + 1) → Int)
    (i j : Fin (n + 1)) : Complex :=
  ((μ i : Complex) - 1 - (i.val : Complex)) - ((μ j : Complex) - (j.val : Complex))

private theorem leftEntry_at_weight (D : MatrixAction n V) (μ : Fin (n + 1) → Int)
    (v : V) (hv : LeviHighest D μ v) {i : Fin (n + 1)}
    {σ : Equiv.Perm (LeftSlot i)} {a : LeftSlot i}
    (ha : σ a = a ∧ a ≠ cutSlot i) :
    leftEntry D i (atWeight μ i) σ a (lowerer D i v) =
      -leftShiftScalar μ i (leftLevi i a) • lowerer D i v := by
  have hai : leftLevi i a < i := by
    simpa only [leftLevi_cut] using (leftLevi_lt.mpr (lt_cut_of_ne ha.2))
  simp only [leftEntry, ha.1, leftColumn_prefix ha.2, leftRow_axis, entry, ↓reduceIte,
    LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, (lowered_prefix D μ v hv i).1 _ hai,
    ← add_smul]
  congr 1
  unfold leftShiftScalar atWeight leftLevi
  ring

private theorem raiser_shift_at_weight (D : MatrixAction n V) (μ : Fin (n + 1) → Int)
    (v : V) (hv : LeviHighest D μ v) {i j : Fin (n + 1)} (hj : j < i) :
    (shift D i - shift D j) (lowerer D i v) = leftShiftScalar μ i j • lowerer D i v := by
  simp only [shift, leftShiftScalar, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    lowered_weight_at_cut D μ v hv i, (lowered_prefix D μ v hv i).1 j hj, ← sub_smul]

private theorem eigenword {α : Type*} (P : α → Module.End Complex V) (c : α → Complex)
    (w : V) (l : List α) (h : ∀ j ∈ l, P j w = c j • w) :
    (l.map P).prod w = (l.map c).prod • w := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)), map_smul, h j List.mem_cons_self,
      List.map_cons, List.prod_cons, smul_smul, mul_comm]

private noncomputable def raiserEdges (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    List (Fin (n + 2) × Fin (n + 2)) :=
  let path := S.sort.reverse
  ((i :: path).map Fin.castSucc).zipWith Prod.mk (path.map Fin.castSucc ++ [Fin.last (n + 1)])

private noncomputable def raiserTerm (D : MatrixAction n V) (i : Fin (n + 1))
    (S : Finset (Fin (n + 1))) : Module.End Complex V :=
  ((raiserEdges i S).map (fun e => root D e.1 e.2 : _ → Module.End Complex V)).prod *
    ((((Finset.Iio i) \ S).sort).map fun j => shift D i - shift D j).prod

private theorem raiser_eq_sum (D : MatrixAction n V) (i : Fin (n + 1)) :
    raiser D i = ∑ S ∈ (Finset.Iio i).powerset, raiserTerm D i S := by
  unfold raiser raiserTerm raiserEdges
  simp only [List.map_zipWith]

private theorem raiserTerm_at_weight (D : MatrixAction n V) (μ : Fin (n + 1) → Int)
    (v : V) (hv : LeviHighest D μ v) (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    raiserTerm D i S (lowerer D i v) =
      (((Finset.Iio i \ S).sort).map (leftShiftScalar μ i)).prod •
        ((raiserEdges i S).map (fun e => root D e.1 e.2 : _ → Module.End Complex V)).prod (lowerer D i v) := by
  unfold raiserTerm
  rw [mul_apply_eq_comp, eigenword (fun j => shift D i - shift D j) (leftShiftScalar μ i)
    (lowerer D i v) _ (fun j hj => raiser_shift_at_weight D μ v hv
      (Finset.mem_Iio.mp (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp hj)).1)),
    map_smul]

private theorem leftWord_at_weight (D : MatrixAction n V) (μ : Fin (n + 1) → Int)
    (v : V) (hv : LeviHighest D μ v) (i : Fin (n + 1)) (σ : Equiv.Perm (LeftSlot i)) :
    ((leftSlots i).map (leftEntry D i (atWeight μ i) σ)).prod (lowerer D i v) =
      (((leftKept σ).map (leftLevi i)).map (fun j => -leftShiftScalar μ i j)).prod •
        ((leftEdges σ).map (fun e => root D e.1 e.2 : _ → Module.End Complex V)).prod (lowerer D i v) := by
  classical
  let p : LeftSlot i → Prop := fun a => σ a = a ∧ a ≠ cutSlot i
  rw [ordered_word_apply_filter p (leftEntry D i (atWeight μ i) σ)
    (fun a => -leftShiftScalar μ i (leftLevi i a)) (leftSlots i) (lowerer D i v)
    (fun a _ ha => leftEntry_at_weight D μ v hv ha)
    (fun a _ b _ ha hb => diagonal_commute_leftEntry D _ ha hb)]
  congr 1
  · unfold leftKept
    rw [List.map_map]
    rfl
  · unfold leftEdges
    rw [List.map_map]
    congr 2
    apply List.map_congr_left
    intro a ha
    apply leftEntry_offdiag
    simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using (List.mem_filter.mp ha).2

/-- Pure finite classification sufficient for the left-minor normalization. The cut
slot is always in the edge word, including when the permutation fixes it. -/
structure CapelliLeftChainData (n : Nat) where
  perm : ∀ i : Fin (n + 1),
    {S : Finset (Fin (n + 1)) // S ∈ (Finset.Iio i).powerset} ≃
      {σ : Equiv.Perm (LeftSlot i) // leftGood σ}
  sign : ∀ (i : Fin (n + 1)) (S : {S : Finset (Fin (n + 1)) //
      S ∈ (Finset.Iio i).powerset}), signC (perm i S).val = (-1 : Complex) ^ S.val.card
  kept : ∀ (i : Fin (n + 1)) (S : {S : Finset (Fin (n + 1)) //
      S ∈ (Finset.Iio i).powerset}),
    (leftKept (perm i S).val).map (leftLevi i) = (Finset.Iio i \ S.val).sort.reverse
  edges : ∀ (i : Fin (n + 1)) (S : {S : Finset (Fin (n + 1)) //
      S ∈ (Finset.Iio i).powerset}), leftEdges (perm i S).val = raiserEdges i S.val

private theorem leftLevi_injective (i : Fin (n + 1)) : Function.Injective (leftLevi i) := by
  intro a b h
  exact Fin.ext (congrArg (fun j : Fin (n + 1) => j.val) h)

private theorem leftLevi_surj_below {i j : Fin (n + 1)} (hj : j < i) :
    ∃ a : LeftSlot i, leftLevi i a = j :=
  ⟨⟨j.val, Nat.lt_succ_of_lt hj⟩, rfl⟩

private noncomputable def leftRest (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    List (LeftSlot i) := by
  classical
  exact (leftSlots i).filter fun a => decide (leftLevi i a ∈ S)

private theorem mem_leftRest {i : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    {a : LeftSlot i} : a ∈ leftRest i S ↔ leftLevi i a ∈ S := by
  classical
  simp [leftRest, mem_leftSlots]

private theorem leftRest_indices {i : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (hS : S ⊆ Finset.Iio i) : (leftRest i S).map (leftLevi i) = S.sort.reverse := by
  classical
  refine List.SortedGT.eq_of_mem_iff ?_ (Finset.sortedLT_sort S).reverse ?_
  · have hd : (leftRest i S).Pairwise (· > ·) := (leftSlots_decreasing i).filter _
    exact (hd.map (leftLevi i) (S := (· > ·)) (fun _ _ h => leftLevi_lt.mpr h)).sortedGT
  · intro j
    simp only [List.mem_map, mem_leftRest, List.mem_reverse, Finset.mem_sort]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hj
      obtain ⟨a, rfl⟩ := leftLevi_surj_below (Finset.mem_Iio.mp (hS hj))
      exact ⟨a, hj, rfl⟩

private noncomputable def leftPath (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    List (LeftSlot i) := cutSlot i :: leftRest i S

private theorem leftPath_decreasing {i : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (hS : S ⊆ Finset.Iio i) : (leftPath i S).Pairwise (· > ·) := by
  classical
  apply List.pairwise_cons.mpr
  refine ⟨?_, (leftSlots_decreasing i).filter _⟩
  intro a ha
  have h := Finset.mem_Iio.mp (hS (mem_leftRest.mp ha))
  exact leftLevi_lt.mp ((leftLevi_cut i).symm ▸ h)

private theorem formPerm_rises_to_head {α : Type*} [LinearOrder α]
    (top : α) (tail : List α) (hd : (top :: tail).Pairwise (· > ·)) :
    ∀ a, a < (top :: tail).formPerm a → (top :: tail).formPerm a = top := by
  let path := top :: tail
  have hnd : path.Nodup := hd.imp fun h => ne_of_gt h
  intro a ha
  have hm : a ∈ path := List.mem_of_formPerm_apply_ne (ne_of_gt ha)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  by_cases hnext : j + 1 < path.length
  · rw [List.formPerm_apply_lt_getElem path hnd j hnext] at ha
    exact (ha.not_gt ((descending_get (l := path) hd _ _).mpr (Nat.lt_succ_self j))).elim
  · have hsum : j + 1 = path.length := by omega
    have hmod : (j + 1) % path.length = 0 := by rw [hsum, Nat.mod_self]
    rw [List.formPerm_apply_getElem path hnd j hj]
    simp only [hmod]
    rfl

private theorem leftPath_moves_iff {i : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (hS : S ⊆ Finset.Iio i) {a : LeftSlot i} (ha : a ≠ cutSlot i) :
    (leftPath i S).formPerm a ≠ a ↔ leftLevi i a ∈ S := by
  constructor
  · intro h
    exact mem_leftRest.mp ((List.mem_cons.mp (List.mem_of_formPerm_apply_ne h)).resolve_left ha)
  · intro h
    have hm := mem_leftRest.mpr h
    have hlen : 2 ≤ (leftPath i S).length := by
      have ht := List.length_pos_of_mem hm
      simp [leftPath]
      omega
    exact (List.formPerm_apply_mem_ne_self_iff (leftPath i S)
      ((leftPath_decreasing hS).imp fun h => ne_of_gt h) a
      (List.mem_cons_of_mem _ hm)).mpr hlen

private noncomputable def leftChainOf {i : Fin (n + 1)}
    (σ : Equiv.Perm (LeftSlot i)) : Finset (Fin (n + 1)) := by
  classical
  exact (Finset.Iio i).filter fun j => ∃ a : LeftSlot i, leftLevi i a = j ∧ σ a ≠ a

private theorem leftChainOf_sub {i : Fin (n + 1)} (σ : Equiv.Perm (LeftSlot i)) :
    leftChainOf σ ⊆ Finset.Iio i := Finset.filter_subset _ _

private theorem leftChainOf_mem_iff {i : Fin (n + 1)} (σ : Equiv.Perm (LeftSlot i))
    {a : LeftSlot i} (ha : a ≠ cutSlot i) :
    leftLevi i a ∈ leftChainOf σ ↔ σ a ≠ a := by
  classical
  simp only [leftChainOf, Finset.mem_filter, Finset.mem_Iio]
  constructor
  · rintro ⟨_, b, hb, hm⟩
    rwa [leftLevi_injective i hb] at hm
  · intro hm
    refine ⟨?_, a, rfl, hm⟩
    simpa only [leftLevi_cut] using (leftLevi_lt.mpr (lt_cut_of_ne ha))

private theorem leftChainOf_path {i : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (hS : S ⊆ Finset.Iio i) : leftChainOf (leftPath i S).formPerm = S := by
  ext j
  by_cases hj : j < i
  · obtain ⟨a, rfl⟩ := leftLevi_surj_below hj
    have ha : a ≠ cutSlot i := by
      intro h
      rw [h, leftLevi_cut] at hj
      exact (lt_irrefl _ hj)
    exact (leftChainOf_mem_iff _ ha).trans (leftPath_moves_iff hS ha)
  · refine iff_of_false (fun h => hj (Finset.mem_Iio.mp (leftChainOf_sub _ h))) ?_
    exact fun h => hj (Finset.mem_Iio.mp (hS h))

private theorem leftPath_chainOf {i : Fin (n + 1)} {σ : Equiv.Perm (LeftSlot i)}
    (hσ : leftGood σ) : (leftPath i (leftChainOf σ)).formPerm = σ := by
  symm
  refine eq_formPerm_of_descending σ (cutSlot i) (leftRest i (leftChainOf σ))
    (leftPath_decreasing (leftChainOf_sub σ)) ?_ hσ
  intro a
  by_cases ha : a = cutSlot i
  · simp [ha]
  · simp [ha, mem_leftRest, leftChainOf_mem_iff σ ha]

private noncomputable def leftChainEquiv (i : Fin (n + 1)) :
    {S : Finset (Fin (n + 1)) // S ∈ (Finset.Iio i).powerset} ≃
      {σ : Equiv.Perm (LeftSlot i) // leftGood σ} where
  toFun S := ⟨(leftPath i S.val).formPerm,
    formPerm_rises_to_head _ _ (leftPath_decreasing (Finset.mem_powerset.mp S.property))⟩
  invFun σ := ⟨leftChainOf σ.val, Finset.mem_powerset.mpr (leftChainOf_sub σ.val)⟩
  left_inv S := Subtype.ext (leftChainOf_path (Finset.mem_powerset.mp S.property))
  right_inv σ := Subtype.ext (leftPath_chainOf σ.property)

private theorem signC_formPerm_cons {k : Nat} (a : Fin k) (l : List (Fin k))
    (h : (a :: l).Nodup) : signC (a :: l).formPerm = (-1 : Complex) ^ l.length := by
  induction l generalizing a with
  | nil => simp [signC]
  | cons b l ih =>
    have hab : a ≠ b := fun he => h.notMem (he ▸ List.mem_cons_self)
    rw [List.formPerm_cons_cons, show signC (Equiv.swap a b * (b :: l).formPerm) =
      signC (Equiv.swap a b) * signC (b :: l).formPerm by simp [signC, hab],
      ih b h.of_cons]
    simp [signC, Equiv.Perm.sign_swap hab, pow_succ']

private theorem leftPath_sign {i : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (hS : S ⊆ Finset.Iio i) :
    signC (leftPath i S).formPerm = (-1 : Complex) ^ S.card := by
  have hlength := congrArg List.length (leftRest_indices hS)
  rw [List.length_map, List.length_reverse, Finset.length_sort] at hlength
  exact (signC_formPerm_cons _ _ ((leftPath_decreasing hS).imp fun h => ne_of_gt h)).trans
    (congrArg ((-1 : Complex) ^ ·) hlength)

private theorem leftPath_kept {i : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (hS : S ⊆ Finset.Iio i) :
    (leftKept (leftPath i S).formPerm).map (leftLevi i) = (Finset.Iio i \ S).sort.reverse := by
  classical
  refine List.SortedGT.eq_of_mem_iff ?_ (Finset.sortedLT_sort _).reverse ?_
  · have hd : (leftKept (leftPath i S).formPerm).Pairwise (· > ·) :=
      (leftSlots_decreasing i).filter _
    exact (hd.map (leftLevi i) (S := (· > ·)) (fun _ _ h => leftLevi_lt.mpr h)).sortedGT
  · intro j
    simp only [leftKept, List.mem_map, List.mem_filter, mem_leftSlots, decide_eq_true_eq,
      true_and, List.mem_reverse, Finset.mem_sort, Finset.mem_sdiff, Finset.mem_Iio]
    constructor
    · rintro ⟨a, ⟨hf, ha⟩, rfl⟩
      constructor
      · simpa only [leftLevi_cut] using (leftLevi_lt.mpr (lt_cut_of_ne ha))
      · exact fun hm => (leftPath_moves_iff hS ha).mpr hm hf
    · rintro ⟨hj, hS'⟩
      obtain ⟨a, rfl⟩ := leftLevi_surj_below hj
      have ha : a ≠ cutSlot i := by
        intro h
        rw [h, leftLevi_cut] at hj
        exact lt_irrefl _ hj
      exact ⟨a, ⟨not_not.mp (fun h => hS' ((leftPath_moves_iff hS ha).mp h)), ha⟩, rfl⟩

private theorem formPerm_map_rotate {α : Type*} [DecidableEq α]
    (l : List α) (h : l.Nodup) : l.map (l.formPerm : α → α) = l.rotate 1 := by
  apply List.ext_getElem (by simp)
  intro k hk hk'
  simp only [List.length_map] at hk
  simp only [List.getElem_map, List.getElem_rotate, List.formPerm_apply_getElem l h k hk]

private theorem zipWith_formPerm {α β γ : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (r : α → β) (c : α → γ) :
    (l.map fun a => (r a, c (l.formPerm a))) =
      (l.map r).zipWith Prod.mk ((l.rotate 1).map c) := by
  rw [← formPerm_map_rotate l hl]
  induction l generalizing r c with
  | nil => rfl
  | cons a l _ =>
    -- At this point the list permutation is just a fixed function on the list.
    simp only [List.map_map, List.zipWith_map_left, List.zipWith_map_right,
      List.zipWith_self]
    rfl

private theorem leftPath_edges {i : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (hS : S ⊆ Finset.Iio i) : leftEdges (leftPath i S).formPerm = raiserEdges i S := by
  classical
  let σ := (leftPath i S).formPerm
  let slots := (leftSlots i).filter fun a => !decide (σ a = a ∧ a ≠ cutSlot i)
  have hslots : slots = leftPath i S := by
    refine List.SortedGT.eq_of_mem_iff
      ((leftSlots_decreasing i).filter _).sortedGT (leftPath_decreasing hS).sortedGT ?_
    intro a
    by_cases ha : a = cutSlot i
    · simp [slots, leftPath, ha, mem_leftSlots]
    · simpa [slots, leftPath, ha, mem_leftSlots, mem_leftRest, σ] using (leftPath_moves_iff hS ha)
  change (slots.map fun a => (leftRow i a, leftColumn i (σ a))) = raiserEdges i S
  rw [hslots]
  change ((leftPath i S).map fun a => (leftRow i a, leftColumn i ((leftPath i S).formPerm a))) =
    raiserEdges i S
  rw [zipWith_formPerm _ ((leftPath_decreasing hS).imp fun h => ne_of_gt h)]
  have hrow : (leftRest i S).map (leftRow i) = (S.sort.reverse).map Fin.castSucc := by
    rw [← leftRest_indices hS, List.map_map]
    rfl
  have hcol : (leftRest i S).map (leftColumn i) = (S.sort.reverse).map Fin.castSucc := by
    rw [← hrow]
    apply List.map_congr_left
    intro a ha
    apply leftColumn_prefix
    have hj := Finset.mem_Iio.mp (hS (mem_leftRest.mp ha))
    intro hz
    rw [hz, leftLevi_cut] at hj
    exact lt_irrefl _ hj
  unfold raiserEdges leftPath
  simp only [List.rotate_cons_succ (n := 0), List.rotate_zero, List.map_cons, List.map_append,
    List.map_nil, leftColumn_cut, hrow, hcol, leftRow_axis i (cutSlot i), leftLevi_cut]

/-- The descending-cycle classification for the left Capelli minor. -/
noncomputable def capelliLeftChainData : CapelliLeftChainData n where
  perm := leftChainEquiv
  sign _ S := leftPath_sign (Finset.mem_powerset.mp S.property)
  kept _ S := leftPath_kept (Finset.mem_powerset.mp S.property)
  edges _ S := leftPath_edges (Finset.mem_powerset.mp S.property)

private theorem leftTerm_at_weight (data : CapelliLeftChainData n)
    (D : MatrixAction n V) (μ : Fin (n + 1) → Int) (v : V) (hv : LeviHighest D μ v)
    (i : Fin (n + 1)) (S : {S : Finset (Fin (n + 1)) // S ∈ (Finset.Iio i).powerset}) :
    signC (data.perm i S).val •
        ((leftSlots i).map (leftEntry D i (atWeight μ i) (data.perm i S).val)).prod (lowerer D i v) =
      (-1 : Complex) ^ i.val • raiserTerm D i S.val (lowerer D i v) := by
  rw [leftWord_at_weight D μ v hv i, data.sign, data.kept, data.edges,
    raiserTerm_at_weight D μ v hv i, List.map_reverse, List.prod_reverse]
  have hneg : (((Finset.Iio i \ S.val).sort).map fun j => -leftShiftScalar μ i j) =
      ((((Finset.Iio i \ S.val).sort).map (leftShiftScalar μ i)).map Neg.neg) := by
    rw [List.map_map]
    rfl
  rw [hneg, List.prod_map_neg, List.length_map, Finset.length_sort,
    smul_smul, smul_smul, ← mul_assoc, ← pow_add]
  have hsub := Finset.mem_powerset.mp S.property
  have hcard := Finset.card_sdiff_of_subset hsub
  have hle := Finset.card_le_card hsub
  rw [Fin.card_Iio] at hcard hle
  rw [hcard, Nat.add_sub_of_le hle]

/-- The assigned normalization follows from the exact left row-minor conversion
and the finite descending-cycle classification. -/
private theorem left_capelli_normalization_of_chain_data (data : CapelliLeftChainData n)
    (hconvert : ∀ (D : MatrixAction n V) (i : Fin (n + 1)) (u : Complex),
      columnMinor D (leftRow i) (leftColumn i) u = rowMinor D (leftRow i) (leftColumn i) u) :
    CapelliLeftType (n := n) (V := V) := by
  classical
  intro D μ v hv i
  let u := atWeight μ i
  let w := lowerer D i v
  let f : Equiv.Perm (LeftSlot i) → V := fun σ =>
    signC σ • ((leftSlots i).map (leftEntry D i u σ)).prod w
  let perms : Finset (Equiv.Perm (LeftSlot i)) := Finset.univ.filter leftGood
  have hmem (σ : Equiv.Perm (LeftSlot i)) : σ ∈ perms ↔ leftGood σ := by
    simp [perms]
  have hrow : rowMinor D (leftRow i) (leftColumn i) u w = ∑ σ, f σ := by
    simp only [rowMinor, LinearMap.sum_apply, LinearMap.smul_apply, List.ofFn_eq_map,
      ← List.map_reverse]
    rfl
  have hsurvive : ∑ σ ∈ perms, f σ = ∑ σ, f σ := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro σ _ hσ
    have hbad : ¬ leftGood σ := fun h => hσ ((hmem σ).mpr h)
    unfold leftGood at hbad
    push Not at hbad
    obtain ⟨a, hau, hac⟩ := hbad
    dsimp [f, w, u]
    rw [leftWord_zero_of_up D _ σ _ (lowered_prefix D μ v hv i).2 a hau hac _
      (leftSlots_decreasing i) (mem_leftSlots a), smul_zero]
  have hsum : ∑ S ∈ (Finset.Iio i).powerset, ((-1 : Complex) ^ i.val • raiserTerm D i S w) =
      ∑ σ ∈ perms, f σ := by
    refine Finset.sum_bij (fun S hS => (data.perm i ⟨S, hS⟩).val)
      (fun S hS => (hmem _).mpr (data.perm i ⟨S, hS⟩).property) ?_ ?_ ?_
    · intro S hS T hT h
      exact congrArg Subtype.val ((data.perm i).injective (Subtype.ext h))
    · intro σ hσ
      let S := (data.perm i).symm ⟨σ, (hmem _).mp hσ⟩
      exact ⟨S.val, S.property, congrArg Subtype.val ((data.perm i).apply_symm_apply _)⟩
    · intro S hS
      exact (leftTerm_at_weight data D μ v hv i ⟨S, hS⟩).symm
  change leftMinor D i u w = (-1 : Complex) ^ i.val • raiser D i w
  rw [leftMinor, hconvert, hrow, ← hsurvive, ← hsum, raiser_eq_sum,
    LinearMap.sum_apply, Finset.smul_sum]


/-- The assigned left-minor normalization at the shifted weight.
The column-to-row conversion is the only supplied hypothesis. -/
theorem left_capelli_normalization
    (hconvert : ∀ (D : MatrixAction n V) (i : Fin (n + 1)) (u : Complex),
      columnMinor D (leftRow i) (leftColumn i) u = rowMinor D (leftRow i) (leftColumn i) u) :
    CapelliLeftType (n := n) (V := V) :=
  left_capelli_normalization_of_chain_data capelliLeftChainData hconvert


end
end MolevCapelliEvaluationSupport

#print axioms MolevCapelliEvaluationSupport.left_capelli_normalization
#print axioms MolevCapelliEvaluationSupport.capelliLeftChainData
