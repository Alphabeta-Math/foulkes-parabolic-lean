import CapelliEvaluationBase
import TauCeti.Algebra.Lie.Matrix.Single
import Mathlib.Algebra.BigOperators.Ring.List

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
