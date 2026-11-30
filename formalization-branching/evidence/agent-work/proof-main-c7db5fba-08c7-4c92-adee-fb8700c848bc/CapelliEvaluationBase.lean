import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility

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
noncommutative ordered word, as in Molev (2.21) and (2.26). -/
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

/-- The adjacent-column relation used to reorder the slots in (2.26).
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


/-- Row words for the reverse-row expansion (Molev (2.27)).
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
its sum. This scalar calculation can be used in the passage from (2.26)
to the reverse-row convention of (2.27). -/
theorem symmetric_shifts (D : MatrixAction n V) (a b c d : Fin (n + 2)) (s t : Complex) :
    entry D a b s * entry D c d t + entry D c d s * entry D a b t =
      entry D a b t * entry D c d s + entry D c d t * entry D a b s := by
  unfold entry
  by_cases hab : a = b <;> by_cases hcd : c = d <;>
    simp [hab, hcd, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_add, smul_smul, mul_comm s t] <;> abel

noncomputable def signC {k : Nat} (σ : Equiv.Perm (Fin k)) : Complex :=
  (((Equiv.Perm.sign σ : ℤˣ) : Int) : Complex)

/-- Molev (2.26) with explicitly listed row and column axes. -/
noncomputable def columnMinor (D : MatrixAction n V) {k : Nat}
    (R C : Fin k → Fin (n + 2)) (u : Complex) : Module.End Complex V :=
  ∑ σ : Equiv.Perm (Fin k), signC σ •
    (List.ofFn (fun j : Fin k => entry D (R (σ j)) (C j) (u - (j.val : Complex)))).prod

/-- The equivalent reverse-row convention in Molev (2.27) after reversing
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
The normalized minor in (2.28) includes the sign (-1)^i in zero-based indices. -/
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

/-- Column alternation in Molev (2.26), at an adjacent pair of slots.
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
We move the final column to the cut and use (2.26)–(2.28). This replaces
the localized projector calculation in (2.23) with ordered finite sums
on the given Levi-highest vector. The two normalizations are separate
inputs and must be proved for the all-rank evaluation. -/
theorem assemble_evaluations {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (hright : CapelliRightType (n := n) (V := V))
    (hleft : CapelliLeftType (n := n) (V := V)) :
    MolevCapelliRaiseLowerEvaluationType (n := n) (V := V) :=
  assemble move_capelli_column cut_capelli_at_weight hright hleft

end MolevCapelliEvaluationSupport
