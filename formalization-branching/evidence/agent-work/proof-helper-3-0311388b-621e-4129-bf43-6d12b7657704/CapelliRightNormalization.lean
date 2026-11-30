import CapelliEvaluationBase
import TauCeti.Algebra.Lie.Matrix.Single
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.List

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
