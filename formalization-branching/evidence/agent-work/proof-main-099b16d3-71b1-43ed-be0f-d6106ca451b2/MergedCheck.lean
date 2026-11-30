import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility

/- Xiao's equation (1) invokes Molev's Lemma 2.13 for the exact raising
coefficient. This proof supplies its Capelli evaluation input, the first
identity of Molev (2.25), using the column determinant (2.21) and the path
orders of (2.9) and (2.10).

In arXiv:math/0211289v2, (2.26) and (2.27) describe spanning and basis
vectors, and (2.28) gives the raising coefficient. The ordered minor
straightening below is proved locally. After moving the last column, all
terms that cross the cut vanish by Levi highestness. For the right minor,
the surviving assignments are increasing cycles. For the left minor, the
reverse-row expansion reduces the assignments to descending cycles. Fixed
slots contribute the right Cartan factors, whose values are computed on
the appropriate weight vectors. These two normalizations give the claimed
sign and avoid any division by shifted weights.
-/

set_option maxHeartbeats 2000000

namespace MolevCapelliEvaluationSupport
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]

abbrev MatrixAction (n : Nat) (V : Type*) [AddCommGroup V] [Module Complex V] :=
  Matrix (Fin (n + 2)) (Fin (n + 2)) Complex →ₗ⁅Complex⁆ Module.End Complex V

abbrev root (D : MatrixAction n V) (i j : Fin (n + 2)) := D (Matrix.single i j 1)

noncomputable def shift (D : MatrixAction n V) (i : Fin (n + 1)) :
    Module.End Complex V :=
  root D i.castSucc i.castSucc - (i.val : Complex) • 1

-- Molev (2.10), in the usual order. The last axis becomes 0 under rotation.
noncomputable def lowerer (D : MatrixAction n V) (i : Fin (n + 1)) :
    Module.End Complex V :=
  ∑ S ∈ (Finset.Ioi i).powerset,
    let path := S.sort
    let rows := path.map Fin.castSucc ++ [Fin.last (n + 1)]
    let columns := (i :: path).map Fin.castSucc
    (rows.zipWith (root D) columns).prod *
      (((Finset.Ioi i \ S).sort).map (fun j => shift D i - shift D j)).prod

-- Molev (2.9), with intermediate indices in decreasing order.
noncomputable def raiser (D : MatrixAction n V) (i : Fin (n + 1)) :
    Module.End Complex V :=
  ∑ S ∈ (Finset.Iio i).powerset,
    let path := (S.sort).reverse
    let rows := (i :: path).map Fin.castSucc
    let columns := path.map Fin.castSucc ++ [Fin.last (n + 1)]
    (rows.zipWith (root D) columns).prod *
      (((Finset.Iio i \ S).sort).map (fun j => shift D i - shift D j)).prod

-- Molev (2.21), with columns multiplied in increasing order.
noncomputable def capelli (D : MatrixAction n V) (u : Complex) : Module.End Complex V :=
  ∑ σ : Equiv.Perm (Fin (n + 2)),
    (((Equiv.Perm.sign σ : ℤˣ) : Int) : Complex) •
      (List.ofFn (fun j : Fin (n + 2) =>
        root D (σ j) j + (if σ j = j then (u - (j.val : Complex)) • 1 else 0))).prod

def LeviHighest (D : MatrixAction n V) (μ : Fin (n + 1) → Int) (v : V) : Prop :=
  (∀ i, root D i.castSucc i.castSucc v = (μ i : Complex) • v) ∧
    (∀ i j : Fin (n + 1), i < j → root D i.castSucc j.castSucc v = 0)

-- First identity of (2.25). The Cartan substitution is scalar on v.
def MolevCapelliRaiseLowerEvaluationType :=
  ∀ (D : MatrixAction n V) (μ : Fin (n + 1) → Int) (v : V),
    Antitone μ → LeviHighest D μ v →
    ∀ i : Fin (n + 1),
      capelli D (1 - ((μ i : Complex) - (i.val : Complex))) v =
        (-1 : Complex) ^ (n + 1) • raiser D i (lowerer D i v)

end
end MolevCapelliEvaluationSupport

namespace MolevCapelliEvaluationSupport

attribute [local instance 100] LieRing.ofAssociativeRing
open Module.End

section
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]

private theorem root_bracket (D : MatrixAction n V) (a b i j : Fin (n + 2)) :
    root D a b * root D i j - root D i j * root D a b =
      (if b = i then root D a j else 0) - (if j = a then root D i b else 0) := by
  have h := D.map_lie (Matrix.single a b 1) (Matrix.single i j 1)
  change D _ = root D a b * root D i j - root D i j * root D a b at h
  have hb := Matrix.lie_single_single a b i j (1 : Complex) (1 : Complex)
  simp only [mul_one] at hb
  rw [← h, hb, map_sub]
  split <;> split <;> simp_all [root]

private theorem rank_two_permutations :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  have hs : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro he
    have hp := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) he
    simp at hp
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.card_insert_of_notMem]
  · simp
  · simpa using hs

private theorem rank_two_lowerer (D : MatrixAction 0 V) :
    lowerer D 0 = root D 1 0 := by
  simp [lowerer, show Fin.castSucc (0 : Fin 1) = 0 from rfl,
    show Fin.last 1 = (1 : Fin 2) from rfl]

private theorem rank_two_raiser (D : MatrixAction 0 V) :
    raiser D 0 = root D 0 1 := by
  have hi : Finset.Iio (0 : Fin 1) = ∅ := by
    ext j
    rw [Subsingleton.elim j 0]
    simp
  simp [raiser, hi, show Fin.castSucc (0 : Fin 1) = 0 from rfl,
    show Fin.last 1 = (1 : Fin 2) from rfl]

private theorem rank_two_capelli (D : MatrixAction 0 V) (u : Complex) :
    capelli D u =
      (root D 0 0 + u • 1) * (root D 1 1 + (u - 1) • 1) -
        root D 1 0 * root D 0 1 := by
  unfold capelli
  rw [rank_two_permutations, Finset.sum_insert, Finset.sum_singleton]
  · simp [List.ofFn_succ, Fin.succ_zero_eq_one, sub_eq_add_neg]
  · simp [Equiv.Perm.ext_iff]

/-- Xiao (1), scalar evaluation input in ambient rank two.
After specializing Molev (2.25), the diagonal product commutes the first
Cartan element to the right. The matrix-unit bracket gives the required sign. -/
theorem rank_two_evaluation :
    MolevCapelliRaiseLowerEvaluationType (n := 0) (V := V) := by
  intro D μ v _ hv i
  have hi : i = 0 := by
    apply Fin.ext
    have h := i.isLt
    change i.val = 0
    omega
  subst i
  have hv0 := hv.1 0
  change root D 0 0 v = (μ 0 : Complex) • v at hv0
  rw [rank_two_lowerer, rank_two_raiser, rank_two_capelli]
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Nat.zero_add, pow_one]
  let T : Module.End Complex V := root D 1 1 + ((1 - (μ 0 : Complex)) - 1) • 1
  have hc : Commute (root D 0 0) T := by
    have ha := root_bracket D 0 0 1 1
    have hd : Commute (root D 0 0) (root D 1 1) := by
      exact sub_eq_zero.mp (by simpa using ha)
    exact hd.add_right ((Commute.one_right _).smul_right _)
  have hh : Commute (root D 0 0 + (1 - (μ 0 : Complex)) • 1) T :=
    hc.add_left ((Commute.one_left _).smul_left _)
  change ((root D 0 0 + (1 - (μ 0 : Complex)) • 1) * T -
    root D 1 0 * root D 0 1) v = -1 • root D 0 1 (root D 1 0 v)
  rw [hh.eq]
  have hh0 : (root D 0 0 + (1 - (μ 0 : Complex)) • 1) v = v := by
    change root D 0 0 v + (1 - (μ 0 : Complex)) • v = v
    rw [hv0, ← add_smul]
    simp
  have hb : root D 0 1 (root D 1 0 v) - root D 1 0 (root D 0 1 v) =
      (μ 0 : Complex) • v - root D 1 1 v := by
    have h := congrArg (fun P : Module.End Complex V => P v) (root_bracket D 0 1 1 0)
    simpa only [ite_true, LinearMap.sub_apply, mul_apply_eq_comp, hv0] using h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, hh0, neg_smul, one_smul]
  change root D 1 1 v + ((1 - (μ 0 : Complex)) - 1) • v -
    root D 1 0 (root D 0 1 v) = -root D 0 1 (root D 1 0 v)
  rw [show (1 - (μ 0 : Complex)) - 1 = -(μ 0 : Complex) by ring, neg_smul]
  have hzero := congrArg (fun t : V => t - ((μ 0 : Complex) • v - root D 1 1 v)) hb
  rw [sub_self] at hzero
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← hzero]
  abel

/-- A shifted matrix entry with the shift attached to the slot in the
noncommutative ordered word, with the shifts of Molev (2.21). -/
noncomputable def entry (D : MatrixAction n V) (a b : Fin (n + 2)) (t : Complex) :
    Module.End Complex V :=
  root D a b + (if a = b then t else 0) • 1

private theorem shifted_bracket (D : MatrixAction n V) (a b c d : Fin (n + 2))
    (s t : Complex) :
    entry D a b s * entry D c d t - entry D c d t * entry D a b s =
      (if b = c then root D a d else 0) - (if d = a then root D c b else 0) := by
  rw [← root_bracket D a b c d]
  unfold entry
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, mul_one, smul_add, smul_smul]
  rw [mul_comm (if c = d then t else 0) (if a = b then s else 0)]
  abel

private theorem entry_sub_one (D : MatrixAction n V) (a b : Fin (n + 2)) (t : Complex) :
    entry D a b (t - 1) = entry D a b t - (if a = b then (1 : Complex) else 0) • 1 := by
  unfold entry
  split
  · simp_all [sub_smul]
    abel
  · simp

private theorem entry_interchange (D : MatrixAction n V) (a b c d : Fin (n + 2))
    (t : Complex) :
    entry D a b t * entry D c d (t - 1) - entry D c d t * entry D a b (t - 1) =
      ((if b = c then root D a d else 0) - (if d = a then root D c b else 0)) +
        (if a = b then root D c d else 0) - (if c = d then root D a b else 0) := by
  rw [entry_sub_one, entry_sub_one]
  have h := shifted_bracket D a b c d t t
  calc
    _ = (entry D a b t * entry D c d t - entry D c d t * entry D a b t) +
        (if a = b then (1 : Complex) else 0) • entry D c d t -
        (if c = d then (1 : Complex) else 0) • entry D a b t := by
          simp only [mul_sub, Algebra.mul_smul_comm, mul_one]
          abel_nf
    _ = _ := by
      rw [h]
      by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [entry, hab, hcd]
      abel

/-- The adjacent-column relation used to reorder the slots of the Capelli word.
The bracket cancels the difference of the two column shifts. -/
theorem adjacent_columns (D : MatrixAction n V) (a b r s : Fin (n + 2)) (t : Complex) :
    (entry D r a t * entry D s b (t - 1) -
      entry D s a t * entry D r b (t - 1)) =
    -(entry D r b t * entry D s a (t - 1) -
      entry D s b t * entry D r a (t - 1)) := by
  calc
    _ = (entry D r a t * entry D s b (t - 1) -
        entry D s b t * entry D r a (t - 1)) +
        (entry D r b t * entry D s a (t - 1) -
        entry D s a t * entry D r b (t - 1)) -
        (entry D r b t * entry D s a (t - 1) -
        entry D s b t * entry D r a (t - 1)) := by abel
    _ = _ := by
      rw [entry_interchange, entry_interchange]
      simp only [eq_comm (a := a) (b := s), eq_comm (a := b) (b := r),
        eq_comm (a := b) (b := s), eq_comm (a := a) (b := r)]
      abel

/-- Entries whose columns are Levi axes. The indices and shifts in a word
are kept symbolic throughout the straightening argument. -/
abbrev LeviColumn (n : Nat) := Fin (n + 2) × Fin (n + 1) × Complex

noncomputable def columnWord (D : MatrixAction n V) (l : List (LeviColumn n)) :
    Module.End Complex V :=
  (l.map fun (r, c, t) => entry D r c.castSucc t).prod

/-- In the right minor of the cut, a positive Levi root can be pushed to
the right through columns strictly above its row. Each bracket that survives
has the same row and another strictly greater Levi column. -/
theorem positive_through_column_word (D : MatrixAction n V) (μ : Fin (n + 1) → Int)
    (v : V) (hv : LeviHighest D μ v) (a : Fin (n + 1))
    (l : List (LeviColumn n)) (hl : ∀ e ∈ l, a < e.2.1)
    (b : Fin (n + 1)) (hab : a < b) :
    root D a.castSucc b.castSucc (columnWord D l v) = 0 := by
  induction l generalizing b with
  | nil => simpa [columnWord] using hv.2 a b hab
  | cons e l ih =>
    obtain ⟨r, c, t⟩ := e
    have hc : a < c := hl _ (List.mem_cons_self)
    have ht : ∀ e ∈ l, a < (e : LeviColumn n).2.1 :=
      fun e he => hl e (List.mem_cons_of_mem _ he)
    have hca : c.castSucc ≠ a.castSucc := by
      intro he
      exact (ne_of_gt hc) (Fin.castSucc_injective _ he)
    let w := columnWord D l v
    have hb : root D a.castSucc b.castSucc * entry D r c.castSucc t -
        entry D r c.castSucc t * root D a.castSucc b.castSucc =
        if b.castSucc = r then root D a.castSucc c.castSucc else 0 := by
      simpa [entry, ne_of_lt hab, hca] using
        shifted_bracket D a.castSucc b.castSucc r c.castSucc 0 t
    have hb' := congrArg (fun P : Module.End Complex V => P w) (sub_eq_iff_eq_add.mp hb)
    simp only [columnWord, List.map_cons, List.prod_cons, mul_apply_eq_comp]
    change root D a.castSucc b.castSucc (entry D r c.castSucc t w) = 0
    rw [← mul_apply_eq_comp, hb']
    have hw : root D a.castSucc b.castSucc w = 0 := ih ht b hab
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hw, map_zero, add_zero]
    by_cases h : b.castSucc = r
    · have hz : root D a.castSucc c.castSucc w = 0 := ih ht c hc
      simp [h, hz]
    · simp [h]

/-- A diagonal shifted to zero on the initial Levi weight still acts as
zero after any word omitting its row and its column. This handles row i
at the first column of the right block. -/
theorem zero_diagonal_through_column_word (D : MatrixAction n V)
    (μ : Fin (n + 1) → Int) (v : V) (hv : LeviHighest D μ v) (a : Fin (n + 1))
    (l : List (LeviColumn n))
    (hl : ∀ e ∈ l, e.1 ≠ a.castSucc ∧ e.2.1 ≠ a) :
    entry D a.castSucc a.castSucc (-(μ a : Complex)) (columnWord D l v) = 0 := by
  induction l with
  | nil => simp [columnWord, entry, hv.1 a]
  | cons e l ih =>
    obtain ⟨r, c, t⟩ := e
    obtain ⟨hr, hc⟩ := hl _ List.mem_cons_self
    have ht : ∀ e ∈ l, (e : LeviColumn n).1 ≠ a.castSucc ∧ e.2.1 ≠ a :=
      fun e he => hl e (List.mem_cons_of_mem _ he)
    have hb : Commute (entry D a.castSucc a.castSucc (-(μ a : Complex)))
        (entry D r c.castSucc t) := by
      apply sub_eq_zero.mp
      have hca : c.castSucc ≠ a.castSucc := fun h => hc (Fin.castSucc_injective _ h)
      simpa [hr.symm, hca] using
        shifted_bracket D a.castSucc a.castSucc r c.castSucc (-(μ a : Complex)) t
    simp only [columnWord, List.map_cons, List.prod_cons, mul_apply_eq_comp]
    change entry D a.castSucc a.castSucc (-(μ a : Complex)) (entry D r c.castSucc t
      (columnWord D l v)) = 0
    rw [← mul_apply_eq_comp, hb.eq, mul_apply_eq_comp, ih ht, map_zero]

/-- Terms in the right block at the shifted parameter vanish whenever the
row assignment uses a row weakly before the cut. The two cases correspond to
a positive root and to the zero shifted diagonal at the cut. -/
theorem right_word_zero_of_row_le (D : MatrixAction n V)
    (μ : Fin (n + 1) → Int) (v : V) (hv : LeviHighest D μ v) (i : Fin (n + 1))
    (l : List (LeviColumn n))
    (hcols : l.Pairwise fun e f => e.2.1 < f.2.1)
    (hrows : l.Pairwise fun e f => e.1 ≠ f.1)
    (hcut : ∀ e ∈ l, i ≤ e.2.1)
    (hshift : ∀ e ∈ l, e.2.1 = i → e.2.2 = -(μ i : Complex))
    (hbad : ∃ e ∈ l, e.1 ≤ i.castSucc) :
    columnWord D l v = 0 := by
  induction l with
  | nil => simp at hbad
  | cons e l ih =>
    obtain ⟨r, c, t⟩ := e
    rw [List.pairwise_cons] at hcols hrows
    rw [show columnWord D ((r, c, t) :: l) = entry D r c.castSucc t *
      columnWord D l from rfl, mul_apply_eq_comp]
    obtain ⟨w, hw, hwi⟩ := hbad
    rcases List.mem_cons.mp hw with rfl | hw
    · have hic : i ≤ c := hcut _ List.mem_cons_self
      have he : r ≤ c.castSucc := hwi.trans (Fin.castSucc_le_castSucc_iff.mpr hic)
      rcases lt_or_eq_of_le he with hlt | hr
      · have hrv : r.val < c.val := hlt
        let a : Fin (n + 1) := Fin.castLT r (hrv.trans c.isLt)
        have hac : a < c := hrv
        have ht : ∀ w ∈ l, a < (w : LeviColumn n).2.1 :=
          fun w hw => hac.trans (hcols.1 w hw)
        have hra : a.castSucc = r := Fin.ext rfl
        have hz := positive_through_column_word D μ v hv a l ht c hac
        rw [hra] at hz
        simpa [entry, ne_of_lt hlt] using hz
      · have hci : c = i := Fin.le_antisymm
          (Fin.castSucc_le_castSucc_iff.mp (hr ▸ hwi)) hic
        subst c
        have ht : t = -(μ i : Complex) := hshift _ List.mem_cons_self rfl
        subst t
        subst r
        apply zero_diagonal_through_column_word D μ v hv i l
        intro w hw
        exact ⟨(hrows.1 w hw).symm, ne_of_gt (hcols.1 w hw)⟩
    · rw [ih hcols.2 hrows.2
        (fun w hw => hcut w (List.mem_cons_of_mem _ hw))
        (fun w hw => hshift w (List.mem_cons_of_mem _ hw)) ⟨w, hw, hwi⟩, map_zero]

private theorem commute_roots_of_disjoint (D : MatrixAction n V)
    (a b r s : Fin (n + 2)) (hb : b ≠ r) (hs : s ≠ a) :
    Commute (root D a b) (root D r s) :=
  sub_eq_zero.mp (by simpa [hb, hs] using root_bracket D a b r s)

private theorem commute_list_prod (P : Module.End Complex V)
    (l : List (Module.End Complex V)) (h : ∀ Q ∈ l, Commute P Q) :
    Commute P l.prod := by
  induction l with
  | nil => exact Commute.one_right P
  | cons Q l ih =>
    rw [List.prod_cons]
    exact (h Q List.mem_cons_self).mul_right (ih fun R hR => h R (List.mem_cons_of_mem _ hR))

private theorem commute_zip_prod {α β : Type*} (P : Module.End Complex V)
    (R : α → β → Module.End Complex V) (l : List α) (k : List β)
    (h : ∀ a ∈ l, ∀ b ∈ k, Commute P (R a b)) :
    Commute P (l.zipWith R k).prod := by
  induction l generalizing k with
  | nil => exact Commute.one_right P
  | cons a l ih =>
    cases k with
    | nil => exact Commute.one_right P
    | cons b k =>
      rw [List.zipWith_cons_cons, List.prod_cons]
      exact (h a List.mem_cons_self b List.mem_cons_self).mul_right
        (ih k fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

/-- All factors of the lowerer at the cut use axes at or after i.
Thus lowering preserves the original diagonal weights and positive-root
annihilation strictly before i. This is all the left minor requires. -/
theorem commute_lowerer_with_prefix (D : MatrixAction n V) (i a b : Fin (n + 1))
    (ha : a < i) (hb : b < i) :
    Commute (root D a.castSucc b.castSucc) (lowerer D i) := by
  classical
  let P := root D a.castSucc b.castSucc
  have hroot {r s : Fin (n + 2)} (hr : i.castSucc ≤ r) (hs : i.castSucc ≤ s) :
      Commute P (root D r s) :=
    commute_roots_of_disjoint D _ _ _ _
      (ne_of_lt ((Fin.castSucc_lt_castSucc_iff.mpr hb).trans_le hr))
      (ne_of_gt ((Fin.castSucc_lt_castSucc_iff.mpr ha).trans_le hs))
  have hshift (j : Fin (n + 1)) (hj : i ≤ j) : Commute P (shift D j) :=
    (hroot (Fin.castSucc_le_castSucc_iff.mpr hj) (Fin.castSucc_le_castSucc_iff.mpr hj)).sub_right
      ((Commute.one_right P).smul_right _)
  unfold lowerer
  apply Commute.sum_right
  intro S hS
  have hsub := Finset.mem_powerset.mp hS
  apply Commute.mul_right
  · apply commute_zip_prod
    intro r hr s hs
    apply hroot
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
        exact Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Ioi.mp
          (hsub ((Finset.mem_sort (· ≤ ·)).mp hj))).le
      · have hr' : r = Fin.last (n + 1) := by simpa using hr
        rw [hr']
        exact Fin.le_last _
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
      apply Fin.castSucc_le_castSucc_iff.mpr
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_rfl
      · exact (Finset.mem_Ioi.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp hj))).le
  · apply commute_list_prod
    intro Q hQ
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hQ
    exact (hshift i le_rfl).sub_right (hshift j (Finset.mem_Ioi.mp
      (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp hj)).1).le)


/-- Row words for the local reverse-row expansion.
Keeping the rows within the Levi leaves the column free to be the last axis. -/
abbrev LeviRow (n : Nat) := Fin (n + 1) × Fin (n + 2) × Complex

noncomputable def rowWord (D : MatrixAction n V) (l : List (LeviRow n)) :
    Module.End Complex V :=
  (l.map fun (r, c, t) => entry D r.castSucc c t).prod

/-- The reverse-row counterpart to `positive_through_column_word`.
Only highestness for the fixed Levi column is required. -/
theorem positive_through_row_word (D : MatrixAction n V) (w : V)
    (b : Fin (n + 1)) (hw : ∀ a < b, root D a.castSucc b.castSucc w = 0)
    (l : List (LeviRow n)) (hl : ∀ e ∈ l, e.1 < b)
    (a : Fin (n + 1)) (hab : a < b) :
    root D a.castSucc b.castSucc (rowWord D l w) = 0 := by
  induction l generalizing a with
  | nil => simpa [rowWord] using hw a hab
  | cons e l ih =>
    obtain ⟨r, c, t⟩ := e
    have hr : r < b := hl _ List.mem_cons_self
    have ht : ∀ e ∈ l, (e : LeviRow n).1 < b :=
      fun e he => hl e (List.mem_cons_of_mem _ he)
    have hbr : b.castSucc ≠ r.castSucc :=
      ne_of_gt (Fin.castSucc_lt_castSucc_iff.mpr hr)
    let x := rowWord D l w
    have h : root D a.castSucc b.castSucc * entry D r.castSucc c t -
        entry D r.castSucc c t * root D a.castSucc b.castSucc =
        -(if c = a.castSucc then root D r.castSucc b.castSucc else 0) := by
      simpa [entry, ne_of_lt hab, hbr] using
        shifted_bracket D a.castSucc b.castSucc r.castSucc c 0 t
    have heq := congrArg (fun P : Module.End Complex V => P x) (sub_eq_iff_eq_add.mp h)
    have hzero : root D a.castSucc b.castSucc x = 0 := ih ht a hab
    change root D a.castSucc b.castSucc (entry D r.castSucc c t x) = 0
    rw [← mul_apply_eq_comp, heq]
    simp only [LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp,
      hzero, map_zero, add_zero]
    by_cases hca : c = a.castSucc
    · have hz : root D r.castSucc b.castSucc x = 0 := ih ht r hr
      simp [hca, hz]
    · simp [hca]

/-- Swapping two shifts in the twice-antisymmetrized adjacent pair preserves
its sum. This scalar calculation is used to compare the column and reverse-row conventions. -/
theorem symmetric_shifts (D : MatrixAction n V) (a b c d : Fin (n + 2)) (s t : Complex) :
    entry D a b s * entry D c d t + entry D c d s * entry D a b t =
      entry D a b t * entry D c d s + entry D c d t * entry D a b s := by
  unfold entry
  by_cases hab : a = b <;> by_cases hcd : c = d <;>
    simp [hab, hcd, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_add, smul_smul, mul_comm s t] <;> abel

noncomputable def signC {k : Nat} (σ : Equiv.Perm (Fin k)) : Complex :=
  (((Equiv.Perm.sign σ : ℤˣ) : Int) : Complex)

/-- A column minor with explicitly listed row and column axes and the shifts of Molev (2.21). -/
noncomputable def columnMinor (D : MatrixAction n V) {k : Nat}
    (R C : Fin k → Fin (n + 2)) (u : Complex) : Module.End Complex V :=
  ∑ σ : Equiv.Perm (Fin k), signC σ •
    (List.ofFn (fun j : Fin k => entry D (R (σ j)) (C j) (u - (j.val : Complex)))).prod

/-- The local reverse-row convention after reversing
the list of rows and reindexing the column permutation. -/
noncomputable def rowMinor (D : MatrixAction n V) {k : Nat}
    (R C : Fin k → Fin (n + 2)) (u : Complex) : Module.End Complex V :=
  ∑ σ : Equiv.Perm (Fin k), signC σ •
    (List.ofFn (fun j : Fin k => entry D (R j) (C (σ j)) (u - (j.val : Complex)))).reverse.prod

def movedColumn (i : Fin (n + 1)) (j : Fin (n + 2)) : Fin (n + 2) :=
  if j.val < i.val then j
  else if j.val = i.val then Fin.last (n + 1)
  else ⟨j.val - 1, by omega⟩

def leftRow (i : Fin (n + 1)) (j : Fin (i.val + 1)) : Fin (n + 2) :=
  ⟨j.val, by have := i.isLt; omega⟩

def leftColumn (i : Fin (n + 1)) (j : Fin (i.val + 1)) : Fin (n + 2) :=
  if j.val < i.val then leftRow i j else Fin.last (n + 1)

def rightLeviColumn (i : Fin (n + 1)) (j : Fin (n + 1 - i.val)) : Fin (n + 1) :=
  ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

def rightRow (i : Fin (n + 1)) (j : Fin (n + 1 - i.val)) : Fin (n + 2) :=
  ⟨i.val + j.val + 1, by have := i.isLt; have := j.isLt; omega⟩

noncomputable def atWeight (μ : Fin (n + 1) → Int) (i : Fin (n + 1)) : Complex :=
  1 - ((μ i : Complex) - (i.val : Complex))

noncomputable def leftMinor (D : MatrixAction n V) (i : Fin (n + 1)) (u : Complex) :
    Module.End Complex V :=
  columnMinor D (leftRow i) (leftColumn i) u

noncomputable def rightMinor (D : MatrixAction n V) (i : Fin (n + 1)) (u : Complex) :
    Module.End Complex V :=
  columnMinor D (rightRow i) (Fin.castSucc ∘ rightLeviColumn i) u

/-- Obligation 1. Move the last column from index n+1 to index i.
The position-dependent shifts stay on their slots. -/
def CapelliMovedType :=
  ∀ (D : MatrixAction n V) (i : Fin (n + 1)) (u : Complex),
    capelli D u =
      (-1 : Complex) ^ (n + 1 - i.val) • columnMinor D id (movedColumn i) u

/-- Obligation 2. Cut the moved minor after its first i+1 slots.
The right-block parameter is U-(i+1)=-μ_i. -/
def CapelliCutType :=
  ∀ (D : MatrixAction n V) (μ : Fin (n + 1) → Int) (v : V),
    LeviHighest D μ v → ∀ i : Fin (n + 1),
    columnMinor D id (movedColumn i) (atWeight μ i) v =
      leftMinor D i (atWeight μ i) (rightMinor D i (-(μ i : Complex)) v)

/-- Obligation 3. The right minor gives (2.10) with the same right-ordered
complement factors. -/
def CapelliRightType :=
  ∀ (D : MatrixAction n V) (μ : Fin (n + 1) → Int) (v : V),
    LeviHighest D μ v → ∀ i : Fin (n + 1),
    rightMinor D i (-(μ i : Complex)) v = lowerer D i v

/-- Obligation 4. The left minor gives (2.9) on the lowered vector.
The normalized minor includes the sign (-1)^i in zero-based indices. -/
def CapelliLeftType :=
  ∀ (D : MatrixAction n V) (μ : Fin (n + 1) → Int) (v : V),
    LeviHighest D μ v → ∀ i : Fin (n + 1),
    leftMinor D i (atWeight μ i) (lowerer D i v) =
      (-1 : Complex) ^ i.val • raiser D i (lowerer D i v)

/-- Assembly of the quantum-minor route to Molev (2.25), used in Xiao (1).
This checks the connection, including the precise order of the two operators
and the total sign. Each of the four minor identities is an explicit input. -/
theorem assemble
    (hmoved : CapelliMovedType (n := n) (V := V))
    (hcut : CapelliCutType (n := n) (V := V))
    (hright : CapelliRightType (n := n) (V := V))
    (hleft : CapelliLeftType (n := n) (V := V)) :
    MolevCapelliRaiseLowerEvaluationType (n := n) (V := V) := by
  intro D μ v _ hv i
  change capelli D (atWeight μ i) v =
    (-1 : Complex) ^ (n + 1) • raiser D i (lowerer D i v)
  rw [hmoved D i, LinearMap.smul_apply, hcut D μ v hv i,
    hright D μ v hv i, hleft D μ v hv i, smul_smul, ← pow_add]
  have hi : n + 1 - i.val + i.val = n + 1 := Nat.sub_add_cancel i.isLt.le
  rw [hi]

private theorem weighted_product {H P Q : Module.End Complex V} {a b : Complex}
    (hP : H * P - P * H = a • P) (hQ : H * Q - Q * H = b • Q) :
    H * (P * Q) - (P * Q) * H = (a + b) • (P * Q) := by
  calc
    _ = (H * P - P * H) * Q + P * (H * Q - Q * H) := by noncomm_ring
    _ = _ := by rw [hP, hQ, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_smul]

private def diagonalDelta (a r : Fin (n + 2)) : Complex := if a = r then 1 else 0

private theorem diagonal_root_weight (D : MatrixAction n V) (a r s : Fin (n + 2)) :
    root D a a * root D r s - root D r s * root D a a =
      (diagonalDelta a r - diagonalDelta a s) • root D r s := by
  rw [root_bracket]
  by_cases hr : a = r <;> by_cases hs : a = s <;> simp_all [diagonalDelta, eq_comm]

private theorem diagonal_path_weight (D : MatrixAction n V) (a i z : Fin (n + 2))
    (p : List (Fin (n + 2))) :
    let P := ((p ++ [z]).zipWith (root D) (i :: p)).prod
    root D a a * P - P * root D a a = (diagonalDelta a z - diagonalDelta a i) • P := by
  induction p generalizing i with
  | nil => simpa using diagonal_root_weight D a z i
  | cons j p ih =>
    simp only [List.cons_append, List.zipWith_cons_cons, List.prod_cons]
    have h := weighted_product (diagonal_root_weight D a j i) (ih j)
    rwa [show diagonalDelta a j - diagonalDelta a i +
      (diagonalDelta a z - diagonalDelta a j) = diagonalDelta a z - diagonalDelta a i by ring] at h

private theorem diagonal_commute_shift (D : MatrixAction n V) (a : Fin (n + 2))
    (j : Fin (n + 1)) : Commute (root D a a) (shift D j) := by
  apply Commute.sub_right
  · exact sub_eq_zero.mp (by simpa using diagonal_root_weight D a j.castSucc j.castSucc)
  · exact (Commute.one_right _).smul_right _

/-- The Cartan factor at the cut is evaluated after the lowerer has acted.
The path bracket telescopes to the weight of its endpoints, as in the
checked raising-coefficient support for Xiao (1). -/
theorem lowered_weight_at_cut (D : MatrixAction n V) (μ : Fin (n + 1) → Int)
    (v : V) (hv : LeviHighest D μ v) (i : Fin (n + 1)) :
    root D i.castSucc i.castSucc (lowerer D i v) =
      ((μ i : Complex) - 1) • lowerer D i v := by
  let H := root D i.castSucc i.castSucc
  have hweight : H * lowerer D i - lowerer D i * H = (-1 : Complex) • lowerer D i := by
    unfold lowerer
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro S _
    let p := S.sort
    let Q := (((Finset.Ioi i \ S).sort).map (fun j => shift D i - shift D j)).prod
    have hQ : Commute H Q := by
      apply commute_list_prod
      intro T hT
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hT
      exact (diagonal_commute_shift D i.castSucc i).sub_right
        (diagonal_commute_shift D i.castSucc j)
    have hQ' : H * Q - Q * H = (0 : Complex) • Q := by
      simp [hQ.eq]
    have hP := diagonal_path_weight D i.castSucc i.castSucc (Fin.last (n + 1))
      (p.map Fin.castSucc)
    have hn : i.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last i
    have hh := weighted_product hP hQ'
    simpa [p, Q, H, diagonalDelta, hn] using hh
  have h := congrArg (fun T : Module.End Complex V => T v) hweight
  change H (lowerer D i v) - lowerer D i (H v) = (-1 : Complex) • lowerer D i v at h
  rw [sub_eq_iff_eq_add, show H v = (μ i : Complex) • v from hv.1 i,
    map_smul, ← add_smul] at h
  simpa [sub_eq_add_neg, add_comm] using h

/-- Move selected scalar-eigenvector factors through the other factors of
an ordered word. The selected factors may be interleaved and the unselected
factors retain their original order. -/
theorem ordered_word_apply_filter {α : Type*} (p : α → Prop) [DecidablePred p]
    (P : α → Module.End Complex V) (c : α → Complex) (l : List α) (v : V)
    (he : ∀ a ∈ l, p a → P a v = c a • v)
    (hc : ∀ a ∈ l, ∀ b ∈ l, p a → ¬p b → Commute (P a) (P b)) :
    (l.map P).prod v =
      ((l.filter fun a => decide (p a)).map c).prod •
        ((l.filter fun a => !decide (p a)).map P).prod v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := ih (fun b hb => he b (List.mem_cons_of_mem _ hb))
      (fun b hb d hd => hc b (List.mem_cons_of_mem _ hb) d (List.mem_cons_of_mem _ hd))
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ht, map_smul]
    by_cases ha : p a
    · have hcomm : Commute (P a) ((l.filter fun b => !decide (p b)).map P).prod := by
        apply commute_list_prod
        intro Q hQ
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hQ
        have hbf := List.mem_filter.mp hb
        exact hc a List.mem_cons_self b (List.mem_cons_of_mem _ hbf.1) ha (by simpa using hbf.2)
      rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, he a List.mem_cons_self ha, map_smul,
        smul_smul]
      simp [ha, mul_comm]
    · simp [ha, mul_apply_eq_comp]

end
end MolevCapelliEvaluationSupport






namespace MolevCapelliEvaluationSupport

attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]

private theorem signC_mul {k : Nat} (σ τ : Equiv.Perm (Fin k)) :
    signC (σ * τ) = signC σ * signC τ := by
  simp [signC]

private theorem signC_swap {k : Nat} {p q : Fin k} (h : p ≠ q) :
    signC (Equiv.swap p q) = -1 := by
  simp [signC, Equiv.Perm.sign_swap h]

private theorem split_adjacent_prod {A : Type*} [Monoid A] {p q : Nat}
    (f : Fin (p + 2 + q) → A) :
    (List.ofFn f).prod =
      (List.ofFn fun j : Fin p => f ⟨j.val, by have := j.isLt; omega⟩).prod *
      (f ⟨p, by omega⟩ * f ⟨p + 1, by omega⟩) *
      (List.ofFn fun j : Fin q => f ⟨p + 2 + j.val, by have := j.isLt; omega⟩).prod := by
  rw [List.ofFn_add (n := p + 2) (m := q), List.prod_append,
    List.ofFn_add (n := p) (m := 2), List.prod_append]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rfl

private theorem paired_adjacent (D : MatrixAction n V) {p q : Nat}
    (R C : Fin (p + 2 + q) → Fin (n + 2)) (u : Complex)
    (σ : Equiv.Perm (Fin (p + 2 + q))) :
    let a : Fin (p + 2 + q) := ⟨p, by omega⟩
    let b : Fin (p + 2 + q) := ⟨p + 1, by omega⟩
    let τ := Equiv.swap a b
    let W := fun (κ : Equiv.Perm (Fin (p + 2 + q))) (C : Fin (p + 2 + q) → Fin (n + 2)) =>
      (List.ofFn (fun j : Fin (p + 2 + q) =>
        entry D (R (κ j)) (C j) (u - (j.val : Complex)))).prod
    W σ C - W (σ * τ) C = -(W σ (C ∘ τ) - W (σ * τ) (C ∘ τ)) := by
  intro a b τ W
  have hpre (j : Fin p) : τ ⟨j.val, by have := j.isLt; omega⟩ =
      ⟨j.val, by have := j.isLt; omega⟩ := by
    have hj := j.isLt
    apply Equiv.swap_apply_of_ne_of_ne
    · intro he
      have h := congrArg Fin.val he
      change j.val = p at h
      omega
    · intro he
      have h := congrArg Fin.val he
      change j.val = p + 1 at h
      omega
  have hpost (j : Fin q) : τ ⟨p + 2 + j.val, by have := j.isLt; omega⟩ =
      ⟨p + 2 + j.val, by have := j.isLt; omega⟩ := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro he
      have h := congrArg Fin.val he
      change p + 2 + j.val = p at h
      omega
    · intro he
      have h := congrArg Fin.val he
      change p + 2 + j.val = p + 1 at h
      omega
  have ha : τ (⟨p, by omega⟩ : Fin (p + 2 + q)) = ⟨p + 1, by omega⟩ :=
    Equiv.swap_apply_left _ _
  have hb : τ (⟨p + 1, by omega⟩ : Fin (p + 2 + q)) = ⟨p, by omega⟩ :=
    Equiv.swap_apply_right _ _
  have ht : u - ((p + 1 : Nat) : Complex) = u - (p : Complex) - 1 := by
    push_cast
    ring
  change W σ C - W (σ * τ) C = -(W σ (C ∘ τ) - W (σ * τ) (C ∘ τ))
  dsimp only [W]
  simp only [split_adjacent_prod, Equiv.Perm.mul_apply, Function.comp_apply, hpre, hpost, ha, hb]
  rw [ht]
  simp only [← sub_mul, ← mul_sub]
  rw [adjacent_columns, mul_neg, neg_mul]

/-- Column alternation at an adjacent pair of slots.
Averaging the two row assignments retains the order of every other factor. -/
theorem columnMinor_adjacent_swap (D : MatrixAction n V) {p q : Nat}
    (R C : Fin (p + 2 + q) → Fin (n + 2)) (u : Complex) :
    let a : Fin (p + 2 + q) := ⟨p, by omega⟩
    let b : Fin (p + 2 + q) := ⟨p + 1, by omega⟩
    columnMinor D R C u = -columnMinor D R (C ∘ Equiv.swap a b) u := by
  classical
  intro a b
  let τ := Equiv.swap a b
  let W := fun (κ : Equiv.Perm (Fin (p + 2 + q))) (C : Fin (p + 2 + q) → Fin (n + 2)) =>
    (List.ofFn (fun j : Fin (p + 2 + q) =>
      entry D (R (κ j)) (C j) (u - (j.val : Complex)))).prod
  let F := fun (C : Fin (p + 2 + q) → Fin (n + 2)) (σ : Equiv.Perm (Fin (p + 2 + q))) => signC σ • W σ C
  have hab : a ≠ b := by
    intro h
    have h' := congrArg Fin.val h
    change p = p + 1 at h'
    omega
  have hterm (σ : Equiv.Perm (Fin (p + 2 + q))) :
      F C σ + F C (σ * τ) = -(F (C ∘ τ) σ + F (C ∘ τ) (σ * τ)) := by
    dsimp only [F]
    rw [signC_mul, show signC τ = -1 from signC_swap hab, mul_neg, mul_one,
      neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg,
      ← smul_sub, ← smul_sub, ← smul_neg]
    exact congrArg (fun T : Module.End Complex V => signC σ • T) (paired_adjacent D R C u σ)
  have hsum (C' : Fin (p + 2 + q) → Fin (n + 2)) :
      (∑ σ : Equiv.Perm (Fin (p + 2 + q)), F C' (σ * τ)) =
      ∑ σ : Equiv.Perm (Fin (p + 2 + q)), F C' σ :=
    Equiv.sum_comp (Equiv.mulRight τ) (F C')
  have htotal :
      (∑ σ : Equiv.Perm (Fin (p + 2 + q)), (F C σ + F C (σ * τ))) =
      ∑ σ : Equiv.Perm (Fin (p + 2 + q)), -(F (C ∘ τ) σ + F (C ∘ τ) (σ * τ)) :=
    Finset.sum_congr rfl fun σ _ => hterm σ
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum, hsum] at htotal
  change (∑ σ, F C σ) = -(∑ σ, F (C ∘ τ) σ)
  apply (smul_right_injective (Module.End Complex V) (show (2 : Complex) ≠ 0 by norm_num))
  simpa only [two_smul, neg_add_rev] using htotal

end
end MolevCapelliEvaluationSupport



namespace MolevCapelliEvaluationSupport

attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]

private theorem adjacent_swap_at (D : MatrixAction n V) (k p : Nat) (hp : p + 1 < k)
    (R C : Fin k → Fin (n + 2)) (u : Complex) :
    columnMinor D R C u =
      -columnMinor D R (C ∘ Equiv.swap ⟨p, by omega⟩ ⟨p + 1, hp⟩) u := by
  have h : p + 2 ≤ k := by omega
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  exact columnMinor_adjacent_swap D (p := p) (q := q) R C u

private def moveAt (n p : Nat) (j : Fin (n + 2)) : Fin (n + 2) :=
  if j.val < p then j
  else if j.val = p then Fin.last (n + 1)
  else ⟨j.val - 1, by omega⟩

private theorem moveAt_last (n : Nat) : moveAt n (n + 1) = id := by
  funext j
  have hj := j.isLt
  by_cases h : j.val < n + 1
  · simp [moveAt, h]
  · have he : j.val = n + 1 := by omega
    have hj' : j = Fin.last (n + 1) := Fin.ext he
    simp [moveAt, hj']

private theorem moveAt_step (n p : Nat) (hp : p + 1 < n + 2) :
    moveAt n p = moveAt n (p + 1) ∘
      Equiv.swap (⟨p, by omega⟩ : Fin (n + 2)) ⟨p + 1, hp⟩ := by
  funext j
  let a : Fin (n + 2) := ⟨p, by omega⟩
  let b : Fin (n + 2) := ⟨p + 1, hp⟩
  change moveAt n p j = moveAt n (p + 1) (Equiv.swap a b j)
  by_cases h₁ : j = a
  · subst j
    rw [Equiv.swap_apply_left]
    simp [moveAt, a, b]
  by_cases h₂ : j = b
  · subst j
    rw [Equiv.swap_apply_right]
    simp [moveAt, a, b]
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hv₁ : j.val ≠ p := fun h => h₁ (Fin.ext h)
  have hv₂ : j.val ≠ p + 1 := fun h => h₂ (Fin.ext h)
  by_cases hj : j.val < p
  · simp [moveAt, hj, show j.val < p + 1 by omega]
  · simp [moveAt, hj, hv₁, hv₂, show ¬j.val < p + 1 by omega]

private theorem capelli_eq_columnMinor (D : MatrixAction n V) (u : Complex) :
    capelli D u = columnMinor D id id u := by
  unfold capelli columnMinor
  apply Finset.sum_congr rfl
  intro σ _
  dsimp only [signC, id_eq]
  congr 1
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  unfold entry
  by_cases h : σ j = j <;> simp [h]

/-- Moving the last column to the cut requires exactly n+1-i adjacent
interchanges. The shifts remain attached to their positions throughout. -/
theorem move_capelli_column : CapelliMovedType (n := n) (V := V) := by
  intro D i u
  rw [capelli_eq_columnMinor]
  have aux (s : Nat) : ∀ p ≤ n + 1, n + 1 - p = s →
      columnMinor D id id u = (-1 : Complex) ^ s • columnMinor D id (moveAt n p) u := by
    induction s with
    | zero =>
      intro p hp h
      have he : p = n + 1 := by omega
      simp [he, moveAt_last]
    | succ s ih =>
      intro p hp h
      have hp' : p + 1 < n + 2 := by omega
      have hs : n + 1 - (p + 1) = s := by omega
      calc
        _ = (-1 : Complex) ^ s • columnMinor D id (moveAt n (p + 1)) u :=
          ih (p + 1) (by omega) hs
        _ = (-1 : Complex) ^ s • (-columnMinor D id (moveAt n p) u) := by
          rw [adjacent_swap_at D (n + 2) p hp', ← moveAt_step]
        _ = _ := by rw [pow_succ, mul_smul, neg_one_smul]
  exact aux (n + 1 - i.val) i.val i.isLt.le rfl

end
end MolevCapelliEvaluationSupport



namespace MolevCapelliEvaluationSupport

attribute [local instance 100] LieRing.ofAssociativeRing
open Module.End

section
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]

private def blockPerm {l r : Nat} (σ : Equiv.Perm (Fin l)) (τ : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin (l + r)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ τ)

private theorem blockPerm_left {l r : Nat}
    (σ : Equiv.Perm (Fin l)) (τ : Equiv.Perm (Fin r)) (j : Fin l) :
    blockPerm σ τ (j.castAdd r) = (σ j).castAdd r := by
  simp [blockPerm, Equiv.permCongr_apply]

private theorem blockPerm_right {l r : Nat}
    (σ : Equiv.Perm (Fin l)) (τ : Equiv.Perm (Fin r)) (j : Fin r) :
    blockPerm σ τ (j.natAdd l) = (τ j).natAdd l := by
  simp [blockPerm, Equiv.permCongr_apply]

private theorem blockPerm_injection {l r : Nat} :
    Function.Injective (fun x : Equiv.Perm (Fin l) × Equiv.Perm (Fin r) =>
      blockPerm x.1 x.2) := by
  rintro ⟨σ, τ⟩ ⟨σ', τ'⟩ h
  apply Prod.ext <;> apply Equiv.ext
  · intro j
    have he := congrArg (fun f : Equiv.Perm (Fin (l + r)) => f (j.castAdd r)) h
    simp only [blockPerm_left] at he
    have hr := congrArg (fun z : Fin (l + r) => z.val) he
    exact Fin.ext hr
  · intro j
    have he := congrArg (fun f : Equiv.Perm (Fin (l + r)) => f (j.natAdd l)) h
    simp only [blockPerm_right] at he
    apply Fin.ext
    have hh := congrArg (fun z : Fin (l + r) => z.val) he
    change l + (τ j).val = l + (τ' j).val at hh
    change (τ j).val = (τ' j).val
    omega

private theorem exists_blockPerm {l r : Nat} {σ : Equiv.Perm (Fin (l + r))}
    (h : ∀ j : Fin r, l ≤ (σ (j.natAdd l)).val) :
    ∃ σ₁ : Equiv.Perm (Fin l), ∃ σ₂ : Equiv.Perm (Fin r), blockPerm σ₁ σ₂ = σ := by
  let σ' := finSumFinEquiv.symm.permCongr σ
  have hmaps : Set.MapsTo σ' (Set.range Sum.inr) (Set.range Sum.inr) := by
    rintro _ ⟨j, rfl⟩
    have hj := h j
    cases he : σ' (Sum.inr j) with
    | inr j' => exact ⟨j', rfl⟩
    | inl j' =>
      have hk := congrArg (fun x => (finSumFinEquiv x : Fin (l + r)).val) he
      simp [σ', Equiv.permCongr_apply] at hk
      have hl := j'.isLt
      omega
  have hmem := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    ((Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr σ').mpr hmaps)
  obtain ⟨⟨σ₁, σ₂⟩, he⟩ := hmem
  refine ⟨σ₁, σ₂, ?_⟩
  change Equiv.sumCongr σ₁ σ₂ = σ' at he
  unfold blockPerm
  rw [he]
  ext j
  simp [σ', Equiv.permCongr_apply]

private theorem sum_block_perms {L R : Nat} {A : Type*} [AddCommMonoid A]
    (F : Equiv.Perm (Fin (L + R)) → A)
    (hzero : ∀ σ, (∃ j : Fin R, (σ (j.natAdd L)).val < L) → F σ = 0) :
    (∑ σ, F σ) = ∑ σ₁ : Equiv.Perm (Fin L), ∑ σ₂ : Equiv.Perm (Fin R), F (blockPerm σ₁ σ₂) := by
  classical
  let g := fun x : Equiv.Perm (Fin L) × Equiv.Perm (Fin R) => blockPerm x.1 x.2
  have hfilter : (∑ σ ∈ Finset.univ.image g, F σ) = ∑ σ, F σ := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro σ _ hσ
    apply hzero
    by_contra! hc
    obtain ⟨σ₁, σ₂, he⟩ := exists_blockPerm (σ := σ) hc
    exact hσ (Finset.mem_image.mpr ⟨(σ₁, σ₂), Finset.mem_univ _, he⟩)
  rw [← hfilter, Finset.sum_image (fun _ _ _ _ h => blockPerm_injection h)]
  exact Fintype.sum_prod_type _

private theorem signC_blockPerm {L R : Nat} (σ₁ : Equiv.Perm (Fin L))
    (σ₂ : Equiv.Perm (Fin R)) : signC (blockPerm σ₁ σ₂) = signC σ₁ * signC σ₂ := by
  unfold signC blockPerm
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  simp

private theorem split_minor_term (D : MatrixAction n V) {L R : Nat}
    (A C : Fin (L + R) → Fin (n + 2)) (u : Complex)
    (σ₁ : Equiv.Perm (Fin L)) (σ₂ : Equiv.Perm (Fin R)) :
    (List.ofFn fun j : Fin (L + R) =>
      entry D (A (blockPerm σ₁ σ₂ j)) (C j) (u - (j.val : Complex))).prod =
      (List.ofFn fun j : Fin L =>
        entry D (A ((σ₁ j).castAdd R)) (C (j.castAdd R)) (u - (j.val : Complex))).prod *
      (List.ofFn fun j : Fin R =>
        entry D (A ((σ₂ j).natAdd L)) (C (j.natAdd L))
          (u - (L : Complex) - (j.val : Complex))).prod := by
  rw [List.ofFn_add (n := L) (m := R), List.prod_append]
  congr 1
  · have he (j : Fin L) : j.castLE (Nat.le_add_right L R) = j.castAdd R := Fin.ext rfl
    simp only [he, blockPerm_left, Fin.val_castAdd]
  · simp only [blockPerm_right, Fin.val_natAdd, Nat.cast_add, sub_add_eq_sub_sub]

/-- Split the signed ordered minor sum across a cut if every crossed
assignment vanishes on the input vector. No endomorphism factors are reordered.
Mathlib's finite block-permutation classification supplies the reindexing. -/
theorem columnMinor_cut_of_crossing_zero (D : MatrixAction n V) {L R : Nat}
    (A C : Fin (L + R) → Fin (n + 2)) (u : Complex) (v : V)
    (hzero : ∀ σ : Equiv.Perm (Fin (L + R)),
      (∃ j : Fin R, (σ (j.natAdd L)).val < L) →
        (List.ofFn fun k : Fin (L + R) =>
          entry D (A (σ k)) (C k) (u - (k.val : Complex))).prod v = 0) :
    columnMinor D A C u v =
    columnMinor D (A ∘ (fun j : Fin L => j.castAdd R))
      (C ∘ (fun j : Fin L => j.castAdd R)) u
      (columnMinor D (A ∘ (fun j : Fin R => j.natAdd L))
        (C ∘ (fun j : Fin R => j.natAdd L)) (u - (L : Complex)) v) := by
  classical
  unfold columnMinor
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply]
  rw [sum_block_perms]
  · refine Finset.sum_congr rfl fun σ₁ _ => ?_
    simp only [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    rw [signC_blockPerm, split_minor_term, mul_apply_eq_comp, mul_smul, map_smul]
  · intro σ hσ
    rw [hzero σ hσ, smul_zero]

end
end MolevCapelliEvaluationSupport



namespace MolevCapelliEvaluationSupport

attribute [local instance 100] LieRing.ofAssociativeRing
open Module.End

section
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]

private theorem columnMinor_cast (D : MatrixAction n V) {k k' : Nat} (h : k = k')
    (A C : Fin k' → Fin (n + 2)) (u : Complex) :
    columnMinor D (A ∘ Fin.cast h) (C ∘ Fin.cast h) u = columnMinor D A C u := by
  subst k'
  rfl

private theorem cast_left_row (i : Fin (n + 1)) (h : i.val + 1 + (n + 1 - i.val) = n + 2)
    (j : Fin (i.val + 1)) : Fin.cast h (j.castAdd (n + 1 - i.val)) = leftRow i j :=
  Fin.ext rfl

private theorem cast_right_row (i : Fin (n + 1)) (h : i.val + 1 + (n + 1 - i.val) = n + 2)
    (j : Fin (n + 1 - i.val)) : Fin.cast h (j.natAdd (i.val + 1)) = rightRow i j := by
  apply Fin.ext
  change i.val + 1 + j.val = i.val + j.val + 1
  omega

private theorem moved_left_column (i : Fin (n + 1)) (j : Fin (i.val + 1)) :
    movedColumn i (leftRow i j) = leftColumn i j := by
  have h := j.isLt
  by_cases hlt : j.val < i.val
  · simp [movedColumn, leftRow, leftColumn, hlt]
  · have he : j.val = i.val := by omega
    simp [movedColumn, leftRow, leftColumn, he]

private theorem moved_right_column (i : Fin (n + 1)) (j : Fin (n + 1 - i.val)) :
    movedColumn i (rightRow i j) = (rightLeviColumn i j).castSucc := by
  have hlt : ¬ i.val + j.val + 1 < i.val := by omega
  have hne : i.val + j.val + 1 ≠ i.val := by omega
  simp [movedColumn, rightRow, rightLeviColumn, hlt, hne]

private theorem shifted_parameter (μ : Fin (n + 1) → Int) (i : Fin (n + 1)) :
    atWeight μ i - ((i.val + 1 : Nat) : Complex) = -(μ i : Complex) := by
  unfold atWeight
  push_cast
  ring

private theorem right_suffix_zero (D : MatrixAction n V)
    (μ : Fin (n + 1) → Int) (v : V) (hv : LeviHighest D μ v) (i : Fin (n + 1))
    (h : i.val + 1 + (n + 1 - i.val) = n + 2)
    (σ : Equiv.Perm (Fin (i.val + 1 + (n + 1 - i.val))))
    (hbad : ∃ j : Fin (n + 1 - i.val), (σ (j.natAdd (i.val + 1))).val < i.val + 1) :
    (List.ofFn fun k : Fin (i.val + 1 + (n + 1 - i.val)) =>
        entry D (Fin.cast h (σ k)) (movedColumn i (Fin.cast h k))
          (atWeight μ i - (k.val : Complex))).prod v = 0 := by
  rw [List.ofFn_add (n := i.val + 1) (m := n + 1 - i.val), List.prod_append,
    mul_apply_eq_comp]
  let ent := fun j : Fin (n + 1 - i.val) =>
    (Fin.cast h (σ (j.natAdd (i.val + 1))), rightLeviColumn i j,
      atWeight μ i - ((j.natAdd (i.val + 1)).val : Complex))
  have hright :
      (List.ofFn fun j : Fin (n + 1 - i.val) =>
        entry D (Fin.cast h (σ (j.natAdd (i.val + 1))))
          (movedColumn i (Fin.cast h (j.natAdd (i.val + 1))))
          (atWeight μ i - ((j.natAdd (i.val + 1)).val : Complex))).prod =
      columnWord D (List.ofFn ent) := by
    simp [columnWord, List.map_ofFn, ent, Function.comp_def, cast_right_row, moved_right_column]
  rw [hright]
  suffices hword : columnWord D (List.ofFn ent) v = 0 by rw [hword, map_zero]
  apply right_word_zero_of_row_le D μ v hv i
  · rw [List.pairwise_ofFn]
    intro a b hab
    change i.val + a.val < i.val + b.val
    exact Nat.add_lt_add_left hab _
  · rw [List.pairwise_ofFn]
    intro a b hab he
    have he' := σ.injective ((Fin.cast_injective h) he)
    have hv' := congrArg Fin.val he'
    change i.val + 1 + a.val = i.val + 1 + b.val at hv'
    have hn : a.val < b.val := hab
    omega
  · intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    change i.val ≤ i.val + j.val
    omega
  · intro e he hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    have hval := congrArg Fin.val hc
    change i.val + j.val = i.val at hval
    have hj : j.val = 0 := by omega
    change atWeight μ i - ((i.val + 1 + j.val : Nat) : Complex) = _
    rw [hj, Nat.add_zero, shifted_parameter]
  · obtain ⟨j, hj⟩ := hbad
    refine ⟨ent j, List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
    change (σ (j.natAdd (i.val + 1))).val ≤ i.val
    omega

/-- The shifted weight kills all crossed assignments, so the moved minor
factors on the supplied highest vector into its left and right minors.
The shift of the right factor is determined by the length of the left block. -/
theorem cut_capelli_at_weight : CapelliCutType (n := n) (V := V) := by
  intro D μ v hv i
  have h : i.val + 1 + (n + 1 - i.val) = n + 2 := by
    have hi := i.isLt
    omega
  have hf := columnMinor_cut_of_crossing_zero D (A := id ∘ Fin.cast h)
    (C := movedColumn i ∘ Fin.cast h) (atWeight μ i) v
    (right_suffix_zero D μ v hv i h)
  rw [columnMinor_cast D h id (movedColumn i)] at hf
  have hs : atWeight μ i - ((i.val : Complex) + 1) = -(μ i : Complex) := by
    simpa only [Nat.cast_add, Nat.cast_one] using shifted_parameter μ i
  simpa [leftMinor, rightMinor, Function.comp_def, cast_left_row, cast_right_row,
    moved_left_column, moved_right_column, hs] using hf

end
end MolevCapelliEvaluationSupport


namespace MolevCapelliEvaluationSupport

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Checked connection for Xiao (1), via the first identity of Molev (2.25).
We move the final column to the cut and factor the surviving permutations
into two ordered minors. Their normalization uses the weight and highestness
hypotheses on the given vector, with right Cartan factors evaluated only on
the appropriate weight vector. This gives (2.25) via finite straightening in
place of the localized projector expansion of (2.23). -/
theorem assemble_evaluations {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (hright : CapelliRightType (n := n) (V := V))
    (hleft : CapelliLeftType (n := n) (V := V)) :
    MolevCapelliRaiseLowerEvaluationType (n := n) (V := V) :=
  assemble move_capelli_column cut_capelli_at_weight hright hleft

end MolevCapelliEvaluationSupport

namespace MolevCapelliEvaluationSupport

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped BigOperators

section
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]

private theorem minor_root_bracket (D : MatrixAction n V) (a b i j : Fin (n + 2)) :
    root D a b * root D i j - root D i j * root D a b =
      (if b = i then root D a j else 0) - (if j = a then root D i b else 0) := by
  have h := D.map_lie (Matrix.single a b 1) (Matrix.single i j 1)
  change D _ = root D a b * root D i j - root D i j * root D a b at h
  have hb := Matrix.lie_single_single a b i j (1 : Complex) (1 : Complex)
  simp only [mul_one] at hb
  rw [← h, hb, map_sub]
  split <;> split <;> simp_all [root]

private theorem minor_shifted_bracket (D : MatrixAction n V) (a b c d : Fin (n + 2))
    (s t : Complex) :
    entry D a b s * entry D c d t - entry D c d t * entry D a b s =
      (if b = c then root D a d else 0) - (if d = a then root D c b else 0) := by
  rw [← minor_root_bracket D a b c d]
  unfold entry
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, mul_one, smul_add, smul_smul]
  rw [mul_comm (if c = d then t else 0) (if a = b then s else 0)]
  abel

private theorem minor_entry_sub_one (D : MatrixAction n V) (a b : Fin (n + 2)) (t : Complex) :
    entry D a b (t - 1) = entry D a b t - (if a = b then (1 : Complex) else 0) • 1 := by
  unfold entry
  split
  · simp_all [sub_smul]
    abel
  · simp

private theorem minor_split_adjacent_prod {A : Type*} [Monoid A] {p q : Nat}
    (f : Fin (p + 2 + q) → A) :
    (List.ofFn f).prod =
      (List.ofFn fun j : Fin p => f ⟨j.val, by have := j.isLt; omega⟩).prod *
      (f ⟨p, by omega⟩ * f ⟨p + 1, by omega⟩) *
      (List.ofFn fun j : Fin q => f ⟨p + 2 + j.val, by have := j.isLt; omega⟩).prod := by
  rw [List.ofFn_add (n := p + 2) (m := q), List.prod_append,
    List.ofFn_add (n := p) (m := 2), List.prod_append]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rfl

private theorem reversed_interchange (D : MatrixAction n V) (a b c d : Fin (n + 2))
    (t : Complex) :
    entry D a b (t - 1) * entry D c d t - entry D c d (t - 1) * entry D a b t =
      ((if b = c then root D a d else 0) - (if d = a then root D c b else 0)) -
        (if a = b then root D c d else 0) + (if c = d then root D a b else 0) := by
  rw [minor_entry_sub_one, minor_entry_sub_one]
  calc
    _ = (entry D a b t * entry D c d t - entry D c d t * entry D a b t) -
        (if a = b then (1 : Complex) else 0) • entry D c d t +
        (if c = d then (1 : Complex) else 0) • entry D a b t := by
          simp only [sub_mul, Algebra.smul_mul_assoc, one_mul]
          abel
    _ = _ := by
      rw [minor_shifted_bracket]
      by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [entry, hab, hcd]
      abel

private theorem adjacent_rows (D : MatrixAction n V) (a b r s : Fin (n + 2)) (t : Complex) :
    entry D b s (t - 1) * entry D a r t - entry D b r (t - 1) * entry D a s t =
      -(entry D a s (t - 1) * entry D b r t - entry D a r (t - 1) * entry D b s t) := by
  calc
    _ = (entry D b s (t - 1) * entry D a r t - entry D a r (t - 1) * entry D b s t) +
        (entry D a s (t - 1) * entry D b r t - entry D b r (t - 1) * entry D a s t) -
        (entry D a s (t - 1) * entry D b r t - entry D a r (t - 1) * entry D b s t) := by abel
    _ = _ := by
      rw [reversed_interchange, reversed_interchange]
      simp only [eq_comm (a := s) (b := a), eq_comm (a := r) (b := b),
        eq_comm (a := s) (b := b), eq_comm (a := r) (b := a)]
      abel

private theorem minor_signC_mul {k : Nat} (σ τ : Equiv.Perm (Fin k)) :
    signC (σ * τ) = signC σ * signC τ := by simp [signC]

private theorem minor_signC_swap {k : Nat} {p q : Fin k} (h : p ≠ q) :
    signC (Equiv.swap p q) = -1 := by simp [signC, Equiv.Perm.sign_swap h]

private theorem signC_mul_self {k : Nat} (σ : Equiv.Perm (Fin k)) :
    signC σ * signC σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [signC, h]

/-- An adjacent transposition fixes both outside ranges of the word. -/
private theorem adjacent_fix {p q : Nat} (j : Fin (p + 2 + q))
    (h : j.val < p ∨ p + 1 < j.val) :
    Equiv.swap (⟨p, by omega⟩ : Fin (p + 2 + q)) ⟨p + 1, by omega⟩ j = j := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro e
    have := congrArg Fin.val e
    change j.val = p at this
    omega
  · intro e
    have := congrArg Fin.val e
    change j.val = p + 1 at this
    omega

private theorem split_reversed_prod {A : Type*} [Monoid A] {p q : Nat}
    (f : Fin (p + 2 + q) → A) :
    (List.ofFn f).reverse.prod =
      (List.ofFn fun j : Fin q => f ⟨p + 2 + j.val, by have := j.isLt; omega⟩).reverse.prod *
      (f ⟨p + 1, by omega⟩ * f ⟨p, by omega⟩) *
      (List.ofFn fun j : Fin p => f ⟨j.val, by have := j.isLt; omega⟩).reverse.prod := by
  rw [List.ofFn_add (n := p + 2) (m := q), List.reverse_append, List.prod_append,
    List.ofFn_add (n := p) (m := 2), List.reverse_append, List.prod_append]
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  rfl

private theorem paired_reversed (D : MatrixAction n V) {p q : Nat}
    (R C : Fin (p + 2 + q) → Fin (n + 2)) (u : Complex)
    (σ : Equiv.Perm (Fin (p + 2 + q))) :
    let a : Fin (p + 2 + q) := ⟨p, by omega⟩
    let b : Fin (p + 2 + q) := ⟨p + 1, by omega⟩
    let τ := Equiv.swap a b
    let W := fun (R : Fin (p + 2 + q) → Fin (n + 2)) (κ : Equiv.Perm (Fin (p + 2 + q))) =>
      (List.ofFn (fun j : Fin (p + 2 + q) =>
        entry D (R j) (C (κ j)) (u - (j.val : Complex)))).reverse.prod
    W R σ - W R (σ * τ) = -(W (R ∘ τ) σ - W (R ∘ τ) (σ * τ)) := by
  intro a b τ W
  have hpre (j : Fin p) : τ ⟨j.val, by have := j.isLt; omega⟩ =
      ⟨j.val, by have := j.isLt; omega⟩ :=
    adjacent_fix _ (Or.inl j.isLt)
  have hpost (j : Fin q) : τ ⟨p + 2 + j.val, by have := j.isLt; omega⟩ =
      ⟨p + 2 + j.val, by have := j.isLt; omega⟩ :=
    adjacent_fix _ (Or.inr (by change p + 1 < p + 2 + j.val; omega))
  have ha : τ (⟨p, by omega⟩ : Fin (p + 2 + q)) = ⟨p + 1, by omega⟩ :=
    Equiv.swap_apply_left _ _
  have hb : τ (⟨p + 1, by omega⟩ : Fin (p + 2 + q)) = ⟨p, by omega⟩ :=
    Equiv.swap_apply_right _ _
  have ht : u - ((p + 1 : Nat) : Complex) = u - (p : Complex) - 1 := by
    push_cast
    ring
  change W R σ - W R (σ * τ) = -(W (R ∘ τ) σ - W (R ∘ τ) (σ * τ))
  dsimp only [W]
  simp only [split_reversed_prod, Equiv.Perm.mul_apply, Function.comp_apply,
    hpre, hpost, ha, hb]
  rw [ht]
  simp only [← sub_mul, ← mul_sub]
  rw [adjacent_rows, mul_neg, neg_mul]

private theorem rowMinor_adjacent_swap (D : MatrixAction n V) {p q : Nat}
    (R C : Fin (p + 2 + q) → Fin (n + 2)) (u : Complex) :
    let a : Fin (p + 2 + q) := ⟨p, by omega⟩
    let b : Fin (p + 2 + q) := ⟨p + 1, by omega⟩
    rowMinor D R C u = -rowMinor D (R ∘ Equiv.swap a b) C u := by
  classical
  intro a b
  let τ := Equiv.swap a b
  let W := fun (R : Fin (p + 2 + q) → Fin (n + 2)) (κ : Equiv.Perm (Fin (p + 2 + q))) =>
    (List.ofFn (fun j : Fin (p + 2 + q) =>
      entry D (R j) (C (κ j)) (u - (j.val : Complex)))).reverse.prod
  let F := fun R σ => signC σ • W R σ
  have hab : a ≠ b := by
    intro h
    have h' := congrArg Fin.val h
    change p = p + 1 at h'
    omega
  have hterm (σ : Equiv.Perm (Fin (p + 2 + q))) :
      F R σ + F R (σ * τ) = -(F (R ∘ τ) σ + F (R ∘ τ) (σ * τ)) := by
    dsimp only [F]
    rw [minor_signC_mul, show signC τ = -1 from minor_signC_swap hab, mul_neg, mul_one,
      neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg,
      ← smul_sub, ← smul_sub, ← smul_neg]
    exact congrArg (fun T : Module.End Complex V => signC σ • T) (paired_reversed D R C u σ)
  have hsum (R' : Fin (p + 2 + q) → Fin (n + 2)) :
      (∑ σ : Equiv.Perm (Fin (p + 2 + q)), F R' (σ * τ)) =
      ∑ σ : Equiv.Perm (Fin (p + 2 + q)), F R' σ :=
    Equiv.sum_comp (Equiv.mulRight τ) (F R')
  have htotal :
      (∑ σ : Equiv.Perm (Fin (p + 2 + q)), (F R σ + F R (σ * τ))) =
      ∑ σ : Equiv.Perm (Fin (p + 2 + q)), -(F (R ∘ τ) σ + F (R ∘ τ) (σ * τ)) :=
    Finset.sum_congr rfl fun σ _ => hterm σ
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum, hsum] at htotal
  change (∑ σ, F R σ) = -(∑ σ, F (R ∘ τ) σ)
  apply (smul_right_injective (Module.End Complex V) (show (2 : Complex) ≠ 0 by norm_num))
  simpa only [two_smul, neg_add_rev] using htotal

private theorem perm_of_adjacent {k : Nat} (P : Equiv.Perm (Fin k) → Prop)
    (hone : P 1) (hmul : ∀ σ τ, P σ → P τ → P (σ * τ))
    (hadj : ∀ (p : Nat) (hp : p + 1 < k), P (Equiv.swap ⟨p, by omega⟩ ⟨p + 1, hp⟩))
    (σ : Equiv.Perm (Fin k)) : P σ := by
  cases k with
  | zero =>
    have h : σ = 1 := Equiv.ext fun j => Fin.elim0 j
    simpa [h] using hone
  | succ k =>
    have hm : σ ∈ Submonoid.closure (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    induction hm using Submonoid.closure_induction with
    | mem σ h =>
      obtain ⟨i, rfl⟩ := h
      exact hadj i.val (by have := i.isLt; omega)
    | one => exact hone
    | mul x y _ _ hx hy => exact hmul x y hx hy

private theorem alternating_of_adjacent {k : Nat} {X E : Type*}
    [AddCommGroup E] [Module Complex E] (T : (Fin k → X) → E)
    (hadj : ∀ (p : Nat) (hp : p + 1 < k) (x : Fin k → X),
      T x = -T (x ∘ Equiv.swap ⟨p, by omega⟩ ⟨p + 1, hp⟩))
    (σ : Equiv.Perm (Fin k)) (x : Fin k → X) :
    T (x ∘ σ) = signC σ • T x := by
  apply perm_of_adjacent (fun σ => ∀ x, T (x ∘ σ) = signC σ • T x) _ _ _ σ x
  · intro x
    simp [signC]
  · intro σ τ hσ hτ x
    change T ((x ∘ σ) ∘ τ) = signC (σ * τ) • T x
    rw [hτ, hσ, minor_signC_mul, smul_smul, mul_comm (signC τ)]
  · intro p hp x
    have hn : (⟨p, by omega⟩ : Fin k) ≠ ⟨p + 1, hp⟩ := by
      intro h
      have := congrArg Fin.val h
      change p = p + 1 at this
      omega
    rw [minor_signC_swap hn, neg_smul, one_smul]
    simpa only [neg_neg] using (congrArg Neg.neg (hadj p hp x)).symm

private theorem columnMinor_alternating {k : Nat} (D : MatrixAction n V)
    (R C : Fin k → Fin (n + 2)) (u : Complex) (τ : Equiv.Perm (Fin k)) :
    columnMinor D R (C ∘ τ) u = signC τ • columnMinor D R C u := by
  refine alternating_of_adjacent (fun C => columnMinor D R C u) ?_ τ C
  intro p hp C
  have h : p + 2 ≤ k := by omega
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  exact columnMinor_adjacent_swap D (p := p) (q := q) R C u

private theorem rowMinor_alternating {k : Nat} (D : MatrixAction n V)
    (R C : Fin k → Fin (n + 2)) (u : Complex) (σ : Equiv.Perm (Fin k)) :
    rowMinor D (R ∘ σ) C u = signC σ • rowMinor D R C u := by
  refine alternating_of_adjacent (fun R => rowMinor D R C u) ?_ σ R
  intro p hp R
  have h : p + 2 ≤ k := by omega
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  exact rowMinor_adjacent_swap D (p := p) (q := q) R C u

private noncomputable def minorWord (D : MatrixAction n V) {k : Nat}
    (R C : Fin k → Fin (n + 2)) (s : Fin k → Complex)
    (σ τ : Equiv.Perm (Fin k)) : Module.End Complex V :=
  (List.ofFn (fun j => entry D (R (σ j)) (C (τ j)) (s j))).prod

private noncomputable def doubleMinor (D : MatrixAction n V) {k : Nat}
    (R C : Fin k → Fin (n + 2)) (s : Fin k → Complex) : Module.End Complex V :=
  ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
    (signC σ * signC τ) • minorWord D R C s σ τ

private theorem paired_shifts (D : MatrixAction n V) {p q : Nat}
    (R C : Fin (p + 2 + q) → Fin (n + 2)) (s : Fin (p + 2 + q) → Complex)
    (σ τ : Equiv.Perm (Fin (p + 2 + q))) :
    let a : Fin (p + 2 + q) := ⟨p, by omega⟩
    let b : Fin (p + 2 + q) := ⟨p + 1, by omega⟩
    let e := Equiv.swap a b
    minorWord D R C s σ τ + minorWord D R C s (σ * e) (τ * e) =
      minorWord D R C (s ∘ e) σ τ + minorWord D R C (s ∘ e) (σ * e) (τ * e) := by
  intro a b e
  have hpre (j : Fin p) : e ⟨j.val, by have := j.isLt; omega⟩ =
      ⟨j.val, by have := j.isLt; omega⟩ := adjacent_fix _ (Or.inl j.isLt)
  have hpost (j : Fin q) : e ⟨p + 2 + j.val, by have := j.isLt; omega⟩ =
      ⟨p + 2 + j.val, by have := j.isLt; omega⟩ :=
    adjacent_fix _ (Or.inr (by change p + 1 < p + 2 + j.val; omega))
  have ha : e (⟨p, by omega⟩ : Fin (p + 2 + q)) = ⟨p + 1, by omega⟩ := Equiv.swap_apply_left _ _
  have hb : e (⟨p + 1, by omega⟩ : Fin (p + 2 + q)) = ⟨p, by omega⟩ := Equiv.swap_apply_right _ _
  simp only [minorWord, minor_split_adjacent_prod, Equiv.Perm.mul_apply, Function.comp_apply,
    hpre, hpost, ha, hb, ← add_mul, ← mul_add]
  rw [symmetric_shifts]

private theorem doubleMinor_adjacent_shifts (D : MatrixAction n V) {p q : Nat}
    (R C : Fin (p + 2 + q) → Fin (n + 2)) (s : Fin (p + 2 + q) → Complex) :
    let a : Fin (p + 2 + q) := ⟨p, by omega⟩
    let b : Fin (p + 2 + q) := ⟨p + 1, by omega⟩
    doubleMinor D R C (s ∘ Equiv.swap a b) = doubleMinor D R C s := by
  classical
  intro a b
  let e := Equiv.swap a b
  let F := fun (t : Fin (p + 2 + q) → Complex) (σ τ : Equiv.Perm (Fin (p + 2 + q))) =>
    (signC σ * signC τ) • minorWord D R C t σ τ
  have hsign (σ τ : Equiv.Perm (Fin (p + 2 + q))) :
      signC (σ * e) * signC (τ * e) = signC σ * signC τ := by
    rw [minor_signC_mul, minor_signC_mul, mul_mul_mul_comm, signC_mul_self, mul_one]
  have hpair (σ τ : Equiv.Perm (Fin (p + 2 + q))) :
      F s σ τ + F s (σ * e) (τ * e) =
        F (s ∘ e) σ τ + F (s ∘ e) (σ * e) (τ * e) := by
    simp only [F, hsign, ← smul_add]
    exact congrArg (fun T : Module.End Complex V => (signC σ * signC τ) • T)
      (paired_shifts D R C s σ τ)
  have hreindex (t : Fin (p + 2 + q) → Complex) :
      (∑ σ : Equiv.Perm (Fin (p + 2 + q)), ∑ τ : Equiv.Perm (Fin (p + 2 + q)),
        F t (σ * e) (τ * e)) = ∑ σ, ∑ τ, F t σ τ := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin (p + 2 + q)), ∑ τ, F t (σ * e) τ :=
        Finset.sum_congr rfl fun σ _ => Equiv.sum_comp (Equiv.mulRight e) (F t (σ * e))
      _ = _ := Equiv.sum_comp (Equiv.mulRight e) (fun σ => ∑ τ, F t σ τ)
  have htotal :
      (∑ σ : Equiv.Perm (Fin (p + 2 + q)), ∑ τ : Equiv.Perm (Fin (p + 2 + q)),
        (F s σ τ + F s (σ * e) (τ * e))) =
      ∑ σ, ∑ τ, (F (s ∘ e) σ τ + F (s ∘ e) (σ * e) (τ * e)) :=
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => hpair σ τ
  simp_rw [Finset.sum_add_distrib] at htotal
  rw [hreindex, hreindex] at htotal
  change (∑ σ, ∑ τ, F (s ∘ e) σ τ) = ∑ σ, ∑ τ, F s σ τ
  apply (smul_right_injective (Module.End Complex V) (show (2 : Complex) ≠ 0 by norm_num))
  simpa only [two_smul] using htotal.symm

private theorem doubleMinor_perm_shifts {k : Nat} (D : MatrixAction n V)
    (R C : Fin k → Fin (n + 2)) (s : Fin k → Complex) (e : Equiv.Perm (Fin k)) :
    doubleMinor D R C (s ∘ e) = doubleMinor D R C s := by
  apply perm_of_adjacent (fun e => ∀ s, doubleMinor D R C (s ∘ e) = doubleMinor D R C s)
    _ _ _ e s
  · intro s
    rfl
  · intro e f he hf s
    change doubleMinor D R C ((s ∘ e) ∘ f) = doubleMinor D R C s
    rw [hf, he]
  · intro p hp s
    have h : p + 2 ≤ k := by omega
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
    exact doubleMinor_adjacent_shifts D (p := p) (q := q) R C s


private theorem ofFn_reverse_revPerm {k : Nat} {A : Type*} (f : Fin k → A) :
    (List.ofFn f).reverse = List.ofFn (f ∘ Fin.revPerm) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Function.comp_apply]
    congr 1
    apply Fin.ext
    simp [Fin.revPerm, Fin.val_rev]
    omega

private theorem sum_const_perm {k : Nat} (T : Module.End Complex V) :
    (∑ _σ : Equiv.Perm (Fin k), T) = (k.factorial : Complex) • T := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

private theorem doubleMinor_column {k : Nat} (D : MatrixAction n V)
    (R C : Fin k → Fin (n + 2)) (u : Complex) :
    doubleMinor D R C (fun j => u - (j.val : Complex)) =
      (k.factorial : Complex) • columnMinor D R C u := by
  classical
  unfold doubleMinor
  rw [Finset.sum_comm]
  calc
    _ = ∑ τ : Equiv.Perm (Fin k), signC τ • columnMinor D R (C ∘ τ) u := by
      apply Finset.sum_congr rfl
      intro τ _
      unfold columnMinor
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [smul_smul, mul_comm]
      rfl
    _ = ∑ _τ : Equiv.Perm (Fin k), columnMinor D R C u := by
      apply Finset.sum_congr rfl
      intro τ _
      rw [columnMinor_alternating, smul_smul, signC_mul_self, one_smul]
    _ = _ := sum_const_perm _

private theorem doubleMinor_reverse_word {k : Nat} (D : MatrixAction n V)
    (R C : Fin k → Fin (n + 2)) (s : Fin k → Complex) :
    doubleMinor D R C (s ∘ Fin.revPerm) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        (signC σ * signC τ) •
          (List.ofFn (fun j => entry D (R (σ j)) (C (τ j)) (s j))).reverse.prod := by
  classical
  let r : Equiv.Perm (Fin k) := Fin.revPerm
  let F := fun (σ τ : Equiv.Perm (Fin k)) =>
    (signC σ * signC τ) • minorWord D R C (s ∘ r) σ τ
  change (∑ σ, ∑ τ, F σ τ) = _
  calc
    _ = ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k), F (σ * r) (τ * r) := by
      symm
      calc
        _ = ∑ σ : Equiv.Perm (Fin k), ∑ τ, F (σ * r) τ :=
          Finset.sum_congr rfl fun σ _ => Equiv.sum_comp (Equiv.mulRight r) (F (σ * r))
        _ = _ := Equiv.sum_comp (Equiv.mulRight r) (fun σ => ∑ τ, F σ τ)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      simp only [F, minor_signC_mul, mul_mul_mul_comm (signC σ) (signC r) (signC τ) (signC r),
        signC_mul_self, mul_one, minorWord, ofFn_reverse_revPerm]
      rfl

private theorem doubleMinor_row {k : Nat} (D : MatrixAction n V)
    (R C : Fin k → Fin (n + 2)) (u : Complex) :
    doubleMinor D R C ((fun j : Fin k => u - (j.val : Complex)) ∘ Fin.revPerm) =
      (k.factorial : Complex) • rowMinor D R C u := by
  classical
  rw [doubleMinor_reverse_word]
  calc
    _ = ∑ σ : Equiv.Perm (Fin k), signC σ • rowMinor D (R ∘ σ) C u := by
      apply Finset.sum_congr rfl
      intro σ _
      unfold rowMinor
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      rw [smul_smul]
      rfl
    _ = ∑ _σ : Equiv.Perm (Fin k), rowMinor D R C u := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [rowMinor_alternating, smul_smul, signC_mul_self, one_smul]
    _ = _ := sum_const_perm _

/-- The equivalence of two ordered expansions for the local quantum minors.
Averaging over the other axis gives two signed sums. Reversing the word
reindexes both assignments, so only the order of the slot shifts differs. -/
theorem columnMinor_eq_rowMinor (D : MatrixAction n V) {k : Nat}
    (R C : Fin k → Fin (n + 2)) (u : Complex) :
    columnMinor D R C u = rowMinor D R C u := by
  have hk : (k.factorial : Complex) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  apply smul_right_injective (Module.End Complex V) hk
  change (k.factorial : Complex) • columnMinor D R C u =
    (k.factorial : Complex) • rowMinor D R C u
  rw [← doubleMinor_column, ← doubleMinor_row, doubleMinor_perm_shifts]

end
end MolevCapelliEvaluationSupport

namespace MolevCapelliEvaluationSupport

attribute [local instance 100] LieRing.ofAssociativeRing
open Module.End

section
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]

abbrev RightSlot (i : Fin (n + 1)) := Fin (n + 1 - i.val)
abbrev RightPerm (i : Fin (n + 1)) := Equiv.Perm (RightSlot i)

def rightAxes (i : Fin (n + 1)) (σ : RightPerm i) (j : RightSlot i) :
    Fin (n + 2) × Fin (n + 1) :=
  (rightRow i (σ j), rightLeviColumn i j)

def rightAdmissible (i : Fin (n + 1)) (σ : RightPerm i) : Prop :=
  ∀ j : RightSlot i, (rightLeviColumn i j).castSucc ≤ rightRow i (σ j)

def rightDiagonal (i : Fin (n + 1)) (σ : RightPerm i) (j : RightSlot i) : Prop :=
  (rightAxes i σ j).1 = (rightAxes i σ j).2.castSucc

instance (i : Fin (n + 1)) (σ : RightPerm i) : DecidablePred (rightDiagonal i σ) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

def rightDiagonalSlots (i : Fin (n + 1)) (σ : RightPerm i) : List (RightSlot i) :=
  (List.finRange (n + 1 - i.val)).filter fun j => decide (rightDiagonal i σ j)

def rightPathSlots (i : Fin (n + 1)) (σ : RightPerm i) : List (RightSlot i) :=
  (List.finRange (n + 1 - i.val)).filter fun j => !decide (rightDiagonal i σ j)

def lowererPath (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    List (Fin (n + 2)) × List (Fin (n + 2)) :=
  (S.sort.map Fin.castSucc ++ [Fin.last (n + 1)], (i :: S.sort).map Fin.castSucc)

/-- Finite permutation input for the right block. Both lists retain column order. -/
def CapelliRightChainType (n : Nat) : Prop :=
  ∀ i : Fin (n + 1), ∃ e : {σ : RightPerm i // rightAdmissible i σ} ≃
      {S : Finset (Fin (n + 1)) // S ∈ (Finset.Ioi i).powerset},
    ∀ σ, let S := (e σ).val
      let p := lowererPath i S
      let d := (Finset.Ioi i \ S).sort
      (rightPathSlots i σ.val).map (fun j =>
        ((rightAxes i σ.val j).1, (rightAxes i σ.val j).2.castSucc)) =
        p.1.zip p.2 ∧
      (rightDiagonalSlots i σ.val).map (rightLeviColumn i) = d ∧
      signC σ.val = (-1 : Complex) ^ d.length

noncomputable def rightEntry (D : MatrixAction n V) (μ : Fin (n + 1) → Int)
    (i : Fin (n + 1)) (σ : RightPerm i) (j : RightSlot i) : Module.End Complex V :=
  entry D (rightAxes i σ j).1 (rightAxes i σ j).2.castSucc (-(μ i : Complex) - j.val)

noncomputable def rightWord (D : MatrixAction n V) (μ : Fin (n + 1) → Int)
    (i : Fin (n + 1)) (σ : RightPerm i) : Module.End Complex V :=
  ((List.finRange (n + 1 - i.val)).map (rightEntry D μ i σ)).prod

private theorem columnWord_zero_of_positive (D : MatrixAction n V)
    (μ : Fin (n + 1) → Int) (v : V) (hv : LeviHighest D μ v) (l : List (LeviColumn n))
    (hcols : l.Pairwise fun e f => e.2.1 < f.2.1)
    (hbad : ∃ e ∈ l, e.1 < e.2.1.castSucc) :
    columnWord D l v = 0 := by
  induction l with
  | nil => simp at hbad
  | cons e l ih =>
    obtain ⟨r, c, t⟩ := e
    rw [List.pairwise_cons] at hcols
    rw [show columnWord D ((r,c,t) :: l) = entry D r c.castSucc t * columnWord D l from rfl,
      mul_apply_eq_comp]
    obtain ⟨w, hw, hlt⟩ := hbad
    rcases List.mem_cons.mp hw with rfl | hw
    · have hrv : r.val < c.val := hlt
      let a := Fin.castLT r (hrv.trans c.isLt)
      have hac : a < c := hrv
      have hra : a.castSucc = r := Fin.ext rfl
      have ht : ∀ w ∈ l, a < (w : LeviColumn n).2.1 :=
        fun w hw => hac.trans (hcols.1 w hw)
      have hz := positive_through_column_word D μ v hv a l ht c hac
      rw [hra] at hz
      simpa only [entry, ite_eq_right (ne_of_lt hlt), zero_smul, add_zero] using hz
    · rw [ih hcols.2 ⟨w, hw, hlt⟩, map_zero]

private theorem rightWord_zero (D : MatrixAction n V)
    (μ : Fin (n + 1) → Int) (v : V) (hv : LeviHighest D μ v)
    (i : Fin (n + 1)) (σ : RightPerm i) (hbad : ¬ rightAdmissible i σ) :
    rightWord D μ i σ v = 0 := by
  classical
  let f : RightSlot i → LeviColumn n :=
    fun j => ((rightAxes i σ j).1, (rightAxes i σ j).2, -(μ i : Complex) - j.val)
  have hword : rightWord D μ i σ = columnWord D (List.ofFn f) := by
    simp [rightWord, rightEntry, columnWord, List.finRange, List.map_ofFn, Function.comp_def, f]
  rw [hword]
  apply columnWord_zero_of_positive D μ v hv
  · rw [List.pairwise_ofFn]
    intro a b hab
    change i.val + a.val < i.val + b.val
    exact Nat.add_lt_add_left hab _
  · obtain ⟨j, hj⟩ := not_forall.mp hbad
    refine ⟨f j, List.mem_ofFn.mpr ⟨j, rfl⟩, lt_of_not_ge hj⟩

private theorem rightDiagonal_commutes (D : MatrixAction n V)
    (μ : Fin (n + 1) → Int) (i : Fin (n + 1)) (σ : RightPerm i)
    (a b : RightSlot i) (ha : rightDiagonal i σ a) (hb : ¬ rightDiagonal i σ b) :
    Commute (rightEntry D μ i σ a) (rightEntry D μ i σ b) := by
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have hcol : (rightAxes i σ b).2.castSucc ≠ (rightAxes i σ a).2.castSucc := by
    intro he
    have he' := congrArg Fin.val he
    change i.val + b.val = i.val + a.val at he'
    exact hab (Fin.ext (by omega))
  have hrow : (rightAxes i σ a).2.castSucc ≠ (rightAxes i σ b).1 := by
    intro he
    have he' := congrArg Fin.val (ha.trans he)
    change i.val + (σ a).val + 1 = i.val + (σ b).val + 1 at he'
    exact hab (σ.injective (Fin.ext (by omega)))
  change (rightAxes i σ a).1 = (rightAxes i σ a).2.castSucc at ha
  have hb' : (rightAxes i σ b).1 ≠ (rightAxes i σ b).2.castSucc := hb
  unfold rightEntry entry
  rw [ha, ite_eq_left rfl, ite_eq_right hb', zero_smul, add_zero]
  apply (Commute.add_left _ _)
  · apply sub_eq_zero.mp
    have hm := D.map_lie
      (Matrix.single (rightAxes i σ a).2.castSucc (rightAxes i σ a).2.castSucc (1 : Complex))
      (Matrix.single (rightAxes i σ b).1 (rightAxes i σ b).2.castSucc (1 : Complex))
    change D _ = _ * _ - _ * _ at hm
    rw [← hm]
    simp [Matrix.lie_single_single, hcol, hrow]
  · exact (Commute.one_left _).smul_left _

private noncomputable def rightDiff (μ : Fin (n + 1) → Int) (i j : Fin (n + 1)) :
    Complex :=
  ((μ i : Complex) - i.val) - ((μ j : Complex) - j.val)

private theorem rightDiagonal_apply (D : MatrixAction n V)
    (μ : Fin (n + 1) → Int) (v : V) (hv : LeviHighest D μ v)
    (i : Fin (n + 1)) (σ : RightPerm i) (j : RightSlot i) (hj : rightDiagonal i σ j) :
    rightEntry D μ i σ j v = -(rightDiff μ i (rightLeviColumn i j)) • v := by
  change (rightAxes i σ j).1 = (rightAxes i σ j).2.castSucc at hj
  unfold rightEntry entry
  rw [hj, ite_eq_left rfl]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
  change root D (rightLeviColumn i j).castSucc (rightLeviColumn i j).castSucc v + _ = _
  rw [hv.1, ← add_smul]
  congr 1
  simp [rightDiff, rightLeviColumn, Nat.cast_add]
  ring

private theorem lowererComplement_apply (D : MatrixAction n V)
    (μ : Fin (n + 1) → Int) (v : V) (hv : LeviHighest D μ v)
    (i : Fin (n + 1)) (l : List (Fin (n + 1))) :
    (l.map (fun j => shift D i - shift D j)).prod v =
      (l.map (rightDiff μ i)).prod • v := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, map_smul]
    rw [show (shift D i - shift D j) v = rightDiff μ i j • v by
      simp only [shift, LinearMap.sub_apply, hv.1, LinearMap.smul_apply,
        one_apply_eq_self, ← sub_smul, rightDiff]]
    rw [smul_smul, mul_comm]

private theorem rightPath_entries (D : MatrixAction n V)
    (μ : Fin (n + 1) → Int) (i : Fin (n + 1)) (σ : RightPerm i) :
    (rightPathSlots i σ).map (rightEntry D μ i σ) =
      ((rightPathSlots i σ).map (fun j =>
        ((rightAxes i σ j).1, (rightAxes i σ j).2.castSucc))).map
        (fun e => root D e.1 e.2) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  have h : ¬ rightDiagonal i σ j := by
    have h' := (List.mem_filter.mp hj).2
    simpa using h'
  simp [rightEntry, entry, show (rightAxes i σ j).1 ≠ (rightAxes i σ j).2.castSucc from h]

private theorem lowererPath_zip (D : MatrixAction n V) (p q : List (Fin (n + 2))) :
    (p.zip q).map (fun e => root D e.1 e.2) = p.zipWith (root D) q := by
  induction p generalizing q with
  | nil => simp
  | cons a p ih =>
    cases q with
    | nil => simp
    | cons b q => simp [ih]

private theorem rightTerm_eq (D : MatrixAction n V)
    (μ : Fin (n + 1) → Int) (v : V) (hv : LeviHighest D μ v)
    (i : Fin (n + 1)) (σ : RightPerm i) (S : Finset (Fin (n + 1)))
    (hp : (rightPathSlots i σ).map (fun j =>
        ((rightAxes i σ j).1, (rightAxes i σ j).2.castSucc)) =
        (lowererPath i S).1.zip (lowererPath i S).2)
    (hd : (rightDiagonalSlots i σ).map (rightLeviColumn i) = (Finset.Ioi i \ S).sort)
    (hs : signC σ = (-1 : Complex) ^ ((Finset.Ioi i \ S).sort).length) :
    signC σ • rightWord D μ i σ v =
      ((lowererPath i S).1.zipWith (root D) (lowererPath i S).2).prod
        ((((Finset.Ioi i \ S).sort).map (fun j => shift D i - shift D j)).prod v) := by
  have h := ordered_word_apply_filter (rightDiagonal i σ) (rightEntry D μ i σ)
    (fun j => -(rightDiff μ i (rightLeviColumn i j))) (List.finRange (n + 1 - i.val)) v
    (fun j _ hj => rightDiagonal_apply D μ v hv i σ j hj)
    (fun a _ b _ ha hb => rightDiagonal_commutes D μ i σ a b ha hb)
  change rightWord D μ i σ v =
    ((rightDiagonalSlots i σ).map (fun j => -(rightDiff μ i (rightLeviColumn i j)))).prod •
    ((rightPathSlots i σ).map (rightEntry D μ i σ)).prod v at h
  have hdiag : (rightDiagonalSlots i σ).map (fun j => -(rightDiff μ i (rightLeviColumn i j))) =
      (((Finset.Ioi i \ S).sort).map (rightDiff μ i)).map Neg.neg := by
    rw [← hd]
    simp only [List.map_map, Function.comp_def]
  rw [h, rightPath_entries, hp, lowererPath_zip, hdiag, List.prod_map_neg, List.length_map,
    hs, lowererComplement_apply D μ v hv, map_smul, smul_smul, ← mul_assoc, ← mul_pow]
  norm_num

theorem capelliRight_of_chain (hchain : CapelliRightChainType n) :
    CapelliRightType (n := n) (V := V) := by
  classical
  intro D μ v hv i
  obtain ⟨e, he⟩ := hchain i
  change columnMinor D (rightRow i) (Fin.castSucc ∘ rightLeviColumn i) (-(μ i : Complex)) v = _
  unfold columnMinor lowerer
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  have hword (σ : RightPerm i) :
      (List.ofFn (fun j : RightSlot i =>
        entry D (rightRow i (σ j)) (Fin.castSucc (rightLeviColumn i j))
          (-(μ i : Complex) - j.val))).prod = rightWord D μ i σ := by
    simp [rightWord, rightEntry, rightAxes, List.finRange, List.map_ofFn, Function.comp_def]
  simp only [Function.comp_apply, hword]
  let f := fun σ : RightPerm i => signC σ • rightWord D μ i σ v
  let g := fun S : Finset (Fin (n + 1)) =>
    ((lowererPath i S).1.zipWith (root D) (lowererPath i S).2).prod
      ((((Finset.Ioi i \ S).sort).map (fun j => shift D i - shift D j)).prod v)
  change ∑ σ, f σ = ∑ S ∈ (Finset.Ioi i).powerset, g S
  calc
    _ = ∑ σ : {σ : RightPerm i // rightAdmissible i σ}, f σ.val := by
      calc
        _ = ∑ σ ∈ (Finset.univ.filter (rightAdmissible i)), f σ := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro σ _
          by_cases hs : rightAdmissible i σ
          · simp [hs]
          · simp [hs, f, rightWord_zero D μ v hv i σ hs]
        _ = _ := Finset.sum_subtype _ (by simp) f
    _ = ∑ S : {S : Finset (Fin (n + 1)) // S ∈ (Finset.Ioi i).powerset}, g S.val := by
      apply Fintype.sum_equiv e
      intro σ
      obtain ⟨hp, hd, hs⟩ := he σ
      exact rightTerm_eq D μ v hv i σ.val (e σ).val hp hd hs
    _ = _ := by
      exact (Finset.sum_subtype _ (fun _ => Iff.rfl) g).symm

end
end MolevCapelliEvaluationSupport

namespace MolevCapelliEvaluationSupport

private theorem zip_of_increasing_columns {α : Type*} [LinearOrder α]
    (l : List (α × α)) (z : α) (hcols : l.Pairwise fun a b => a.2 < b.2)
    (hforward : ∀ a ∈ l, a.2 < a.1)
    (hrows : (l.map Prod.fst).Perm ((l.map Prod.snd).tail ++ [z])) :
    l = ((l.map Prod.snd).tail ++ [z]).zip (l.map Prod.snd) := by
  induction l with
  | nil => simp at hrows
  | cons a l ih =>
    cases l with
    | nil =>
      have ha : a.1 = z := by simpa using hrows
      have he : (z, a.2) = a := Prod.ext ha.symm rfl
      simp [he]
    | cons b l =>
      have hb : b.2 ∈ ((b :: l).map Prod.snd) ++ [z] := by simp
      have hrow : b.2 ∈ ((a :: b :: l).map Prod.fst) := hrows.mem_iff.mpr hb
      have ha : a.1 = b.2 := by
        rcases List.mem_map.mp hrow with ⟨c, hc, hc'⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hc'
        · have hle : b.2 ≤ c.2 := by
            rcases List.mem_cons.mp hc with rfl | hc
            · exact le_rfl
            · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hcols).2).1 c hc).le
          exact (not_lt_of_ge (hc' ▸ hle) (hforward c (List.mem_cons_of_mem _ hc))).elim
      have ht : ((b :: l).map Prod.fst).Perm (((b :: l).map Prod.snd).tail ++ [z]) := by
        apply List.Perm.cons_inv (a := b.2)
        simpa only [List.map_cons, List.tail_cons, List.cons_append, ha] using hrows
      have hl := ih (List.pairwise_cons.mp hcols).2
        (fun c hc => hforward c (List.mem_cons_of_mem _ hc)) ht
      have hl' : b :: l =
          ((l.map Prod.snd) ++ [z]).zip (b.2 :: l.map Prod.snd) := by
        simpa only [List.map_cons, List.tail_cons] using hl
      have he : (b.2, a.2) = a := Prod.ext ha.symm rfl
      simpa only [List.map_cons, List.tail_cons, List.cons_append, List.zip_cons_cons, he] using
        congrArg (a :: ·) hl'

variable {n : Nat}

private theorem rightColumn_injective (i : Fin (n + 1)) :
    Function.Injective (rightLeviColumn i) := by
  intro a b h
  have h' := congrArg Fin.val h
  change i.val + a.val = i.val + b.val at h'
  exact Fin.ext (by omega)

private theorem rightRow_injective (i : Fin (n + 1)) : Function.Injective (rightRow i) := by
  intro a b h
  have h' := congrArg Fin.val h
  change i.val + a.val + 1 = i.val + b.val + 1 at h'
  exact Fin.ext (by omega)

private theorem exists_rightColumn (i j : Fin (n + 1)) (h : i ≤ j) :
    ∃ k, rightLeviColumn i k = j := by
  have h' : i.val ≤ j.val := h
  have hj := j.isLt
  refine ⟨⟨j.val - i.val, by omega⟩, Fin.ext ?_⟩
  change i.val + (j.val - i.val) = j.val
  omega

private theorem exists_rightRow (i : Fin (n + 1)) (r : Fin (n + 2)) (h : i.castSucc < r) :
    ∃ k, rightRow i k = r := by
  have h' : i.val < r.val := h
  have hr := r.isLt
  refine ⟨⟨r.val - i.val - 1, by omega⟩, Fin.ext ?_⟩
  change i.val + (r.val - i.val - 1) + 1 = r.val
  omega

private theorem mem_rightPathSlots (i : Fin (n + 1)) (σ : RightPerm i) (j : RightSlot i) :
    j ∈ rightPathSlots i σ ↔ ¬ rightDiagonal i σ j := by
  simp [rightPathSlots]

private theorem mem_rightDiagonalSlots (i : Fin (n + 1)) (σ : RightPerm i) (j : RightSlot i) :
    j ∈ rightDiagonalSlots i σ ↔ rightDiagonal i σ j := by
  simp [rightDiagonalSlots]

def rightPathSet (i : Fin (n + 1)) (σ : RightPerm i) : Finset (Fin (n + 1)) :=
  ((rightPathSlots i σ).map (rightLeviColumn i)).toFinset.erase i

theorem rightPathSet_subset (i : Fin (n + 1)) (σ : RightPerm i) :
    rightPathSet i σ ⊆ Finset.Ioi i := by
  intro a ha
  have ⟨hne, hmem⟩ := Finset.mem_erase.mp ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  apply Finset.mem_Ioi.mpr
  apply lt_of_le_of_ne _ hne.symm
  change i.val ≤ i.val + j.val
  omega

private theorem pairwise_rightCols (i : Fin (n + 1)) (p : RightSlot i → Bool) :
    (((List.finRange (n + 1 - i.val)).filter p).map (rightLeviColumn i)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  apply List.Pairwise.filter
  rw [List.finRange, List.pairwise_ofFn]
  intro a b hab
  change i.val + a.val < i.val + b.val
  exact Nat.add_lt_add_left hab _

private theorem eq_sort_of_pairwise_toFinset {α : Type*} [LinearOrder α]
    (l : List α) (S : Finset α) (hl : l.Pairwise (· < ·)) (hs : l.toFinset = S) :
    l = S.sort := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) <;> try exact hl.imp le_of_lt
  · exact Finset.pairwise_sort _ _
  · apply (List.perm_ext_iff_of_nodup (hl.imp ne_of_lt) (Finset.sort_nodup _ _)).mpr
    intro x
    rw [Finset.mem_sort, ← hs, List.mem_toFinset]

private theorem rightPath_cols (i : Fin (n + 1)) (σ : RightPerm i) :
    (rightPathSlots i σ).map (rightLeviColumn i) = i :: (rightPathSet i σ).sort := by
  have hi := i.isLt
  let j : RightSlot i := ⟨0, by omega⟩
  have hji : rightLeviColumn i j = i := Fin.ext (Nat.add_zero i.val)
  have hnot : ¬ rightDiagonal i σ j := by
    intro he
    have he' := congrArg Fin.val he
    change i.val + (σ j).val + 1 = i.val + j.val at he'
    have hj : j.val = 0 := rfl
    omega
  have hmem : i ∈ (rightPathSlots i σ).map (rightLeviColumn i) :=
    List.mem_map.mpr ⟨j, (mem_rightPathSlots i σ j).mpr hnot, hji⟩
  have hc : (rightPathSlots i σ).map (rightLeviColumn i) =
      ((rightPathSlots i σ).map (rightLeviColumn i)).toFinset.sort :=
    eq_sort_of_pairwise_toFinset _ _ (pairwise_rightCols i _) rfl
  have he : ((rightPathSlots i σ).map (rightLeviColumn i)).toFinset =
      insert i (rightPathSet i σ) := by
    rw [rightPathSet, Finset.insert_erase (List.mem_toFinset.mpr hmem)]
  exact hc.trans ((congrArg (fun S : Finset (Fin (n + 1)) => S.sort) he).trans
    (Finset.sort_insert (· ≤ ·)
      (fun b hb => (Finset.mem_Ioi.mp (rightPathSet_subset i σ hb)).le)
      (Finset.notMem_erase _ _)))

theorem rightDiagonal_cols (i : Fin (n + 1)) (σ : RightPerm i) :
    (rightDiagonalSlots i σ).map (rightLeviColumn i) =
      (Finset.Ioi i \ rightPathSet i σ).sort := by
  apply eq_sort_of_pairwise_toFinset _ _ (pairwise_rightCols i _)
  ext a
  rw [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_Ioi, rightPathSet, Finset.mem_erase]
  simp only [List.mem_toFinset]
  constructor
  · intro hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    have hjd := (mem_rightDiagonalSlots i σ j).mp hj
    have hlt : i < rightLeviColumn i j := by
      have he := congrArg Fin.val hjd
      change i.val + (σ j).val + 1 = i.val + j.val at he
      change i.val < i.val + j.val
      omega
    refine ⟨hlt, ?_⟩
    rintro ⟨_, hp⟩
    obtain ⟨k, hk, he⟩ := List.mem_map.mp hp
    have he' := (rightColumn_injective i) he
    subst k
    exact (mem_rightPathSlots i σ j).mp hk hjd
  · rintro ⟨ha, hp⟩
    obtain ⟨j, rfl⟩ := exists_rightColumn i a ha.le
    refine List.mem_map.mpr ⟨j, (mem_rightDiagonalSlots i σ j).mpr ?_, rfl⟩
    by_contra hn
    exact hp ⟨ha.ne', List.mem_map.mpr ⟨j, (mem_rightPathSlots i σ j).mpr hn, rfl⟩⟩

private theorem rightRows_mem (i : Fin (n + 1)) (σ : RightPerm i)
    (r : Fin (n + 2)) :
    r ∈ (rightPathSlots i σ).map (fun k => rightRow i (σ k)) ↔
      r ∈ (rightPathSet i σ).sort.map Fin.castSucc ++ [Fin.last (n + 1)] := by
  constructor
  · intro hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    apply List.mem_append.mpr
    by_cases hlast : rightRow i (σ k) = Fin.last (n + 1)
    · exact Or.inr (by simp [hlast])
    · left
      have hr : (rightRow i (σ k)).val < n + 1 := by
        have hlt := (rightRow i (σ k)).isLt
        have hne : (rightRow i (σ k)).val ≠ n + 1 := fun h => hlast (Fin.ext h)
        omega
      let a := Fin.castLT (rightRow i (σ k)) hr
      have he : a.castSucc = rightRow i (σ k) := Fin.ext rfl
      have ha : i < a := by
        change i.val < i.val + (σ k).val + 1
        omega
      obtain ⟨j, hj⟩ := exists_rightColumn i a ha.le
      have hp : ¬ rightDiagonal i σ j := by
        intro hd
        have hd' : rightRow i (σ j) = (rightLeviColumn i j).castSucc := hd
        rw [hj, he] at hd'
        have hkj := σ.injective ((rightRow_injective i) hd')
        exact (mem_rightPathSlots i σ k).mp hk (hkj ▸ hd)
      refine List.mem_map.mpr ⟨a, Finset.mem_sort _ |>.mpr ?_, he⟩
      apply Finset.mem_erase.mpr
      exact ⟨ha.ne', List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨j, (mem_rightPathSlots i σ j).mpr hp, hj⟩)⟩
  · intro hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      have has : a ∈ rightPathSet i σ := (Finset.mem_sort _).mp ha
      have hia : i < a := Finset.mem_Ioi.mp (rightPathSet_subset i σ has)
      obtain ⟨j, hj, hja⟩ := List.mem_map.mp
        (List.mem_toFinset.mp (Finset.mem_erase.mp has).2)
      obtain ⟨k, hk⟩ := exists_rightRow i a.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hia)
      let b := σ.symm k
      have hrow : rightRow i (σ b) = a.castSucc := by simpa [b] using hk
      refine List.mem_map.mpr ⟨b, (mem_rightPathSlots i σ b).mpr ?_, hrow⟩
      intro hd
      change rightRow i (σ b) = (rightLeviColumn i b).castSucc at hd
      have hab := Fin.castSucc_injective _ (hd.symm.trans hrow)
      have hbj := (rightColumn_injective i) (hab.trans hja.symm)
      exact (mem_rightPathSlots i σ j).mp hj (hbj ▸ hd)
    · have hlast : r = Fin.last (n + 1) := by simpa using hr
      subst r
      have hlt : i.castSucc < Fin.last (n + 1) := i.isLt
      obtain ⟨k, hk⟩ := exists_rightRow i (Fin.last (n + 1)) hlt
      let b := σ.symm k
      have hrow : rightRow i (σ b) = Fin.last (n + 1) := by simpa [b] using hk
      refine List.mem_map.mpr ⟨b, (mem_rightPathSlots i σ b).mpr ?_, hrow⟩
      intro hd
      change rightRow i (σ b) = (rightLeviColumn i b).castSucc at hd
      have he := congrArg Fin.val (hd.symm.trans hrow)
      change (rightLeviColumn i b).val = n + 1 at he
      exact (Nat.ne_of_lt (rightLeviColumn i b).isLt) he

theorem rightPath_pairs (i : Fin (n + 1)) (σ : RightPerm i) (hσ : rightAdmissible i σ) :
    (rightPathSlots i σ).map (fun j =>
      ((rightAxes i σ j).1, (rightAxes i σ j).2.castSucc)) =
    (lowererPath i (rightPathSet i σ)).1.zip (lowererPath i (rightPathSet i σ)).2 := by
  let l := (rightPathSlots i σ).map (fun j =>
    (rightRow i (σ j), (rightLeviColumn i j).castSucc))
  have hcols : l.map Prod.snd = (i :: (rightPathSet i σ).sort).map Fin.castSucc := by
    have h := congrArg (List.map (Fin.castSucc : Fin (n + 1) → Fin (n + 2)))
      (rightPath_cols i σ)
    simpa only [l, List.map_map, Function.comp_def] using h
  have hpw : l.Pairwise fun a b => a.2 < b.2 := by
    rw [← List.pairwise_map]
    have h : ((rightPathSlots i σ).map (rightLeviColumn i)).Pairwise (· < ·) :=
      pairwise_rightCols i _
    rw [List.pairwise_map] at h
    simpa only [l, List.map_map, List.pairwise_map, Function.comp_def,
      Fin.castSucc_lt_castSucc_iff] using h
  have hfwd : ∀ a ∈ l, a.2 < a.1 := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    exact lt_of_le_of_ne (hσ j) (Ne.symm ((mem_rightPathSlots i σ j).mp hj))
  have hrows :
      (l.map Prod.fst).Perm ((l.map Prod.snd).tail ++ [Fin.last (n + 1)]) := by
    rw [hcols]
    simp only [l, List.map_map, List.map_cons, List.tail_cons, Function.comp_def]
    apply (List.perm_ext_iff_of_nodup ?_ ?_).mpr (rightRows_mem i σ)
    · apply List.Nodup.map (fun _ _ h => σ.injective ((rightRow_injective i) h))
      exact (List.nodup_finRange _).filter _
    · apply List.Nodup.append
      · exact (Finset.sort_nodup _ _).map (Fin.castSucc_injective _)
      · simp
      · intro a ha hb
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        have he : b.castSucc = Fin.last (n + 1) := List.mem_singleton.mp hb
        exact (Nat.ne_of_lt b.isLt) (congrArg Fin.val he)
  have hpath := zip_of_increasing_columns l (Fin.last (n + 1)) hpw hfwd hrows
  rw [hcols] at hpath
  exact hpath

def rightPathSubset (i : Fin (n + 1)) (σ : {σ : RightPerm i // rightAdmissible i σ}) :
    {S : Finset (Fin (n + 1)) // S ∈ (Finset.Ioi i).powerset} :=
  ⟨rightPathSet i σ.val, Finset.mem_powerset.mpr (rightPathSet_subset i σ.val)⟩

theorem rightPathSubset_injective (i : Fin (n + 1)) :
    Function.Injective (rightPathSubset i) := by
  intro σ τ h
  have hS : rightPathSet i σ.val = rightPathSet i τ.val := congrArg Subtype.val h
  have hp := (rightPath_pairs i σ.val σ.property).trans
    ((congrArg (fun S => (lowererPath i S).1.zip (lowererPath i S).2) hS).trans
      (rightPath_pairs i τ.val τ.property).symm)
  have hc := (rightPath_cols i σ.val).trans
    ((congrArg (fun S : Finset (Fin (n + 1)) => i :: S.sort) hS).trans
      (rightPath_cols i τ.val).symm)
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro j
  by_cases hs : rightDiagonal i σ.val j
  · have ht : rightDiagonal i τ.val j := by
      by_contra hn
      have hm : rightLeviColumn i j ∈ (rightPathSlots i τ.val).map (rightLeviColumn i) :=
        List.mem_map.mpr ⟨j, (mem_rightPathSlots i τ.val j).mpr hn, rfl⟩
      rw [← hc] at hm
      obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
      have hkj := (rightColumn_injective i) he
      subst k
      exact (mem_rightPathSlots i σ.val j).mp hk hs
    apply rightRow_injective i
    exact hs.trans ht.symm
  · have hm : ((rightAxes i σ.val j).1, (rightAxes i σ.val j).2.castSucc) ∈
        (rightPathSlots i σ.val).map (fun k =>
          ((rightAxes i σ.val k).1, (rightAxes i σ.val k).2.castSucc)) :=
      List.mem_map.mpr ⟨j, (mem_rightPathSlots i σ.val j).mpr hs, rfl⟩
    rw [hp] at hm
    obtain ⟨k, _, he⟩ := List.mem_map.mp hm
    have hkj := (rightColumn_injective i) (Fin.castSucc_injective _ (congrArg Prod.snd he))
    subst k
    exact (rightRow_injective i) (congrArg Prod.fst he).symm

theorem capelliRightChain_of_surjective_and_sign
    (hsurj : ∀ i : Fin (n + 1), Function.Surjective (rightPathSubset i))
    (hsign : ∀ (i : Fin (n + 1)) (σ : {σ : RightPerm i // rightAdmissible i σ}),
      signC σ.val = (-1 : Complex) ^ (rightDiagonalSlots i σ.val).length) :
    CapelliRightChainType n := by
  classical
  intro i
  let e := Equiv.ofBijective (rightPathSubset i) ⟨rightPathSubset_injective i, hsurj i⟩
  refine ⟨e, fun σ => ⟨rightPath_pairs i σ.val σ.property, rightDiagonal_cols i σ.val, ?_⟩⟩
  change signC σ.val = (-1 : Complex) ^ (Finset.Ioi i \ rightPathSet i σ.val).sort.length
  have hlen := congrArg List.length (rightDiagonal_cols i σ.val)
  rw [List.length_map] at hlen
  rw [← hlen]
  exact hsign i σ


private theorem sign_formPerm_of_nodup {α : Type*} [DecidableEq α] [Fintype α]
    (l : List α) (hl : l.Nodup) :
    Equiv.Perm.sign l.formPerm = (-1 : ℤˣ) ^ (l.length - 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      have hab : a ≠ b := fun h => hl.notMem (h ▸ List.mem_cons_self)
      rw [List.formPerm_cons_cons, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, ih hl.of_cons]
      simp [pow_succ']

private theorem formPerm_forward_of_mem {k : Nat} (q : List (Fin k))
    (hinc : q.Pairwise (· < ·)) (j : Fin k) (hj : j ∈ q) :
    j.castSucc < ((q.map Fin.castSucc) ++ [Fin.last k]).formPerm j.castSucc := by
  let l := (q.map Fin.castSucc) ++ [Fin.last k]
  have hsort : l.Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨?_, by simp, ?_⟩
    · simpa only [List.pairwise_map, Fin.castSucc_lt_castSucc_iff] using hinc
    · intro a ha b hb
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
      obtain rfl := List.mem_singleton.mp hb
      exact a.isLt
  have hm : j.castSucc ∈ l := List.mem_append_left _ (List.mem_map.mpr ⟨j, hj, rfl⟩)
  obtain ⟨d, hd, he⟩ := List.mem_iff_getElem.mp hm
  have hq : d < (q.map Fin.castSucc).length := by
    by_contra hn
    have hle := Nat.le_of_not_gt hn
    have hlen : l.length = (q.map Fin.castSucc).length + 1 := by simp [l]
    have heq : d = (q.map Fin.castSucc).length := by omega
    subst d
    have hj' : (Fin.last k : Fin (k+1)) = j.castSucc := by
      simpa only [l, List.getElem_concat_length] using he
    exact (Nat.ne_of_lt j.isLt) (congrArg Fin.val hj').symm
  have hd' : d + 1 < l.length := by
    have hlen : l.length = (q.map Fin.castSucc).length + 1 := by simp [l]
    omega
  change j.castSucc < l.formPerm j.castSucc
  rw [← he, List.formPerm_apply_lt_getElem l (hsort.imp ne_of_lt) d hd']
  exact hsort.rel_getElem_of_lt hd hd' (Nat.lt_succ_self _)

private theorem assignment_from_slots {k : Nat} (z : Fin k) (hz : z.val = 0)
    (q : List (Fin k)) (hinc : q.Pairwise (· < ·)) (hzero : z ∈ q) :
    ∃ σ : Equiv.Perm (Fin k),
      (∀ j : Fin k, j.castSucc ≤ (σ j).succ) ∧
      (∀ j : Fin k, j.castSucc ≠ (σ j).succ ↔ j ∈ q) ∧
      Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (k - q.length) := by
  let l := (q.map Fin.castSucc) ++ [Fin.last k]
  let π := l.formPerm
  have hlast : π (Fin.last k) = 0 := by
    cases q with
    | nil => simp at hzero
    | cons a q =>
      have ha : a = z := by
        rcases List.mem_cons.mp hzero with h | h
        · exact h.symm
        · have hh := (List.pairwise_cons.mp hinc).1 z h
          change a.val < z.val at hh
          omega
      have hcast : a.castSucc = (0 : Fin (k + 1)) := Fin.ext (ha ▸ hz)
      change List.formPerm (a.castSucc :: (q.map Fin.castSucc ++ [Fin.last k])) (Fin.last k) = _
      rw [List.formPerm_cons_concat_apply_last, hcast]
  let ρ := π * (finRotate (k + 1))⁻¹
  let σ := (Equiv.Perm.decomposeFin ρ).2
  have hρ0 : ρ 0 = 0 := by
    have h : (finRotate (k + 1)).symm 0 = Fin.last k :=
      (finRotate (k + 1)).symm_apply_eq.mpr (finRotate_last).symm
    change π ((finRotate (k + 1)).symm 0) = 0
    rw [h, hlast]
  have hρ : Equiv.Perm.decomposeFin.symm (0, σ) = ρ := by
    have he := Equiv.Perm.decomposeFin.symm_apply_apply ρ
    have hh := congrArg (fun e : Equiv.Perm (Fin (k + 1)) => e 0) he
    have hf : (Equiv.Perm.decomposeFin ρ).1 = 0 := by
      change Equiv.Perm.decomposeFin.symm
        ((Equiv.Perm.decomposeFin ρ).1, (Equiv.Perm.decomposeFin ρ).2) 0 = ρ 0 at hh
      simpa only [Equiv.Perm.decomposeFin_symm_apply_zero, hρ0] using hh
    simpa only [← hf, σ, Prod.eta] using he
  have hπ (j : Fin k) : π j.castSucc = (σ j).succ := by
    have h : finRotate (k + 1) j.castSucc = j.succ :=
      Fin.ext (coe_finRotate_of_ne_last (by exact Fin.castSucc_ne_last j))
    have he := congrArg (fun e : Equiv.Perm (Fin (k + 1)) => e j.succ) hρ
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self] at he
    change (σ j).succ = π ((finRotate (k + 1)).symm j.succ) at he
    rw [← h, Equiv.symm_apply_apply] at he
    exact he.symm
  have hmiss (j : Fin k) (hj : j ∉ q) : π j.castSucc = j.castSucc := by
    apply List.formPerm_apply_of_notMem
    simp only [l, List.mem_append, List.mem_map, List.mem_singleton]
    rintro (⟨a, ha, he⟩ | he)
    · exact hj (Fin.castSucc_injective _ he ▸ ha)
    · exact Fin.castSucc_ne_last j he
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro j
    rw [← hπ]
    by_cases hj : j ∈ q
    · exact (formPerm_forward_of_mem q hinc j hj).le
    · exact (hmiss j hj).ge
  · intro j
    rw [← hπ]
    exact ⟨fun h => Classical.byContradiction fun hn => h (hmiss j hn).symm,
      fun hj => (formPerm_forward_of_mem q hinc j hj).ne⟩
  · have hnodup : l.Nodup := by
      apply List.Nodup.append
      · have hn : q.Nodup := hinc.imp ne_of_lt
        exact hn.map (Fin.castSucc_injective _)
      · simp
      · intro a ha hb
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        exact Fin.castSucc_ne_last b (List.mem_singleton.mp hb)
    have hsign := congrArg Equiv.Perm.sign hρ
    have hlen : l.length - 1 = q.length := by simp [l]
    rw [Equiv.Perm.decomposeFin.symm_sign, ite_eq_left rfl, one_mul] at hsign
    change Equiv.Perm.sign σ = Equiv.Perm.sign (l.formPerm * (finRotate (k + 1))⁻¹) at hsign
    rw [hsign, Equiv.Perm.sign_mul, sign_formPerm_of_nodup l hnodup, hlen,
      Equiv.Perm.sign_inv, sign_finRotate, Nat.add_sub_cancel, ← pow_add]
    have hqk : q.length ≤ k := by
      have hsub : q ⊆ List.finRange k := fun a _ => List.mem_finRange a
      have hn : q.Nodup := hinc.imp ne_of_lt
      have hperm := hn.subperm hsub
      simpa using hperm.length_le
    have hexp : q.length + k = (k - q.length) + 2 * q.length := by omega
    rw [hexp, pow_add, pow_mul]
    norm_num

private theorem rightPathSubset_exists_with_sign (i : Fin (n + 1))
    (S : {S : Finset (Fin (n + 1)) // S ∈ (Finset.Ioi i).powerset}) :
    ∃ σ : {σ : RightPerm i // rightAdmissible i σ}, rightPathSubset i σ = S ∧
      signC σ.val = (-1 : Complex) ^ (rightDiagonalSlots i σ.val).length := by
  let k := n + 1 - i.val
  have hi := i.isLt
  let z : Fin k := ⟨0, by dsimp [k]; omega⟩
  let q := (List.finRange k).filter fun j =>
    decide (rightLeviColumn i j = i ∨ rightLeviColumn i j ∈ S.val)
  have hq (j : Fin k) : j ∈ q ↔ rightLeviColumn i j = i ∨ rightLeviColumn i j ∈ S.val := by
    simp [q]
  have hz : z ∈ q := (hq z).mpr (Or.inl (Fin.ext (Nat.add_zero i.val)))
  have hinc : q.Pairwise (· < ·) := by
    apply List.Pairwise.filter
    rw [List.finRange, List.pairwise_ofFn]
    exact fun _ _ h => h
  obtain ⟨σ, hσ, hpath, hsign⟩ := assignment_from_slots z rfl q hinc hz
  have hadm : rightAdmissible i σ := by
    intro j
    have hj : j.val ≤ (σ j).val + 1 := hσ j
    change i.val + j.val ≤ i.val + (σ j).val + 1
    omega
  have hp (j : RightSlot i) : ¬ rightDiagonal i σ j ↔ j ∈ q := by
    rw [← hpath j]
    have he : rightDiagonal i σ j ↔ j.castSucc = (σ j).succ := by
      change rightRow i (σ j) = (rightLeviColumn i j).castSucc ↔ _
      rw [Fin.ext_iff, Fin.ext_iff]
      change (i.val + (σ j).val + 1 = i.val + j.val) ↔ j.val = (σ j).val + 1
      omega
    exact not_congr he
  have hslots : rightPathSlots i σ = q := by
    apply List.filter_congr
    intro j _
    by_cases hj : rightDiagonal i σ j
    · have hn : ¬ (rightLeviColumn i j = i ∨ rightLeviColumn i j ∈ S.val) :=
        fun hs => (hp j).mpr ((hq j).mpr hs) hj
      simp [hj, hn]
    · have hs := (hq j).mp ((hp j).mp hj)
      simp [hj, hs]
  have hlen : (rightDiagonalSlots i σ).length = k - q.length := by
    have hh := List.length_eq_length_filter_add (l := List.finRange k)
      (fun j => decide (rightDiagonal i σ j))
    change (List.finRange k).length =
      (rightDiagonalSlots i σ).length + (rightPathSlots i σ).length at hh
    rw [List.length_finRange, hslots] at hh
    omega
  refine ⟨⟨σ, hadm⟩, ?_, ?_⟩
  · apply Subtype.ext
    change rightPathSet i σ = S.val
    rw [rightPathSet, hslots]
    ext a
    rw [Finset.mem_erase, List.mem_toFinset]
    constructor
    · rintro ⟨hne, hm⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
      exact ((hq j).mp hj).resolve_left hne
    · intro ha
      have hlt : i < a := Finset.mem_Ioi.mp ((Finset.mem_powerset.mp S.property) ha)
      obtain ⟨j, hj⟩ := exists_rightColumn i a hlt.le
      exact ⟨hlt.ne', List.mem_map.mpr ⟨j, (hq j).mpr (Or.inr (hj.symm ▸ ha)), hj⟩⟩
  · rw [hlen, signC, hsign]
    norm_cast

theorem capelliRightChain (n : Nat) : CapelliRightChainType n := by
  apply capelliRightChain_of_surjective_and_sign
  · intro i S
    obtain ⟨σ, he, _⟩ := rightPathSubset_exists_with_sign i S
    exact ⟨σ, he⟩
  · intro i σ
    obtain ⟨τ, he, hsign⟩ := rightPathSubset_exists_with_sign i (rightPathSubset i σ)
    exact (rightPathSubset_injective i he) ▸ hsign

theorem capelliRight {V : Type*} [AddCommGroup V] [Module Complex V] :
    CapelliRightType (n := n) (V := V) :=
  capelliRight_of_chain (capelliRightChain n)

end MolevCapelliEvaluationSupport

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

#check MolevCapelliEvaluationSupport.assemble_evaluations
#check MolevCapelliEvaluationSupport.capelliRight
#check MolevCapelliEvaluationSupport.left_capelli_normalization
#check MolevCapelliEvaluationSupport.columnMinor_eq_rowMinor
theorem MolevCapelliRaiseLowerEvaluation : ∀ {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V],
  MolevCapelliEvaluationSupport.MolevCapelliRaiseLowerEvaluationType (n := n) (V := V) := by
  intro n V _ _
  open MolevCapelliEvaluationSupport in
  exact assemble_evaluations capelliRight
    (left_capelli_normalization fun D i u =>
      columnMinor_eq_rowMinor D (leftRow i) (leftColumn i) u)
#print axioms MolevCapelliRaiseLowerEvaluation
