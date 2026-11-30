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

namespace MolevLowererDetail

attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]

abbrev MatrixAction (n : Nat) (V : Type*) [AddCommGroup V] [Module Complex V] :=
  Matrix (Fin (n + 2)) (Fin (n + 2)) Complex →ₗ⁅Complex⁆ Module.End Complex V

abbrev root (D : MatrixAction n V) (i j : Fin (n + 2)) : Module.End Complex V :=
  D (Matrix.single i j 1)

private abbrev E (D : MatrixAction n V) (i j : Fin (n + 1)) :=
  root D i.castSucc j.castSucc

private abbrev bottom (D : MatrixAction n V) (i : Fin (n + 1)) :=
  root D (Fin.last (n + 1)) i.castSucc

noncomputable def shift (D : MatrixAction n V) (i : Fin (n + 1)) :
    Module.End Complex V :=
  root D i.castSucc i.castSucc - (i.val : Complex) • 1

/-- Molev (2.10). Fin indices are zero-based, so `h_j = E_jj - j`.
The chain runs from i to the last axis and its Cartan product acts first. -/
noncomputable def lowerer (D : MatrixAction n V) (i : Fin (n + 1)) :
    Module.End Complex V :=
  ∑ S ∈ (Finset.Ioi i).powerset,
    let path := S.sort
    let rows := path.map Fin.castSucc ++ [Fin.last (n + 1)]
    let columns := (i :: path).map Fin.castSucc
    (rows.zipWith (root D) columns).prod *
      (((Finset.Ioi i \ S).sort).map (fun j => shift D i - shift D j)).prod

def LeviHighest (D : MatrixAction n V) (μ : Fin (n + 1) → Int) (v : V) : Prop :=
  (∀ i, root D i.castSucc i.castSucc v = (μ i : Complex) • v) ∧
    (∀ i j : Fin (n + 1), i < j → root D i.castSucc j.castSucc v = 0)

private noncomputable def shiftedWeight (μ : Fin (n + 1) → Int) (i : Fin (n + 1)) :
    Complex := (μ i : Complex) - (i.val : Complex)

private noncomputable def pathWord (D : MatrixAction n V) (i : Fin (n + 1)) :
    List (Fin (n + 1)) → Module.End Complex V
  | [] => bottom D i
  | j :: js => E D j i * pathWord D j js

private theorem pathWord_eq_zip (D : MatrixAction n V) (i : Fin (n + 1))
    (path : List (Fin (n + 1))) :
    pathWord D i path =
      ((path.map Fin.castSucc ++ [Fin.last (n + 1)]).zipWith (root D)
        ((i :: path).map Fin.castSucc)).prod := by
  induction path generalizing i with
  | nil => simp [pathWord]
  | cons j path ih => simp [pathWord, ih j]

private theorem sort_prod {ι R : Type*} [LinearOrder ι] [CommMonoid R]
    (f : ι → R) (S : Finset ι) :
    (S.sort.map f).prod = ∏ j ∈ S, f j := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

/-- Evaluate the complementary Cartan factors before acting by the root word.
The scalar parameter stays fixed when the first path vertex changes. -/
private noncomputable def partialLowerer (D : MatrixAction n V)
    (μ : Fin (n + 1) → Int) (v : V) (t : Complex) (i : Fin (n + 1))
    (U : Finset (Fin (n + 1))) : V :=
  ∑ S ∈ U.powerset, (∏ j ∈ U \ S, (t - shiftedWeight μ j)) • pathWord D i S.sort v

variable (D : MatrixAction n V) (μ : Fin (n + 1) → Int) (v : V)

private theorem cartan_eval (h : LeviHighest D μ v) (i j : Fin (n + 1)) :
    (shift D i - shift D j) v = (shiftedWeight μ i - shiftedWeight μ j) • v := by
  simp only [shift, shiftedWeight, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, h.1, sub_smul]

private theorem cartan_list_eval (h : LeviHighest D μ v) (i : Fin (n + 1))
    (L : List (Fin (n + 1))) :
    (L.map (fun j => shift D i - shift D j)).prod v =
      (L.map (fun j => shiftedWeight μ i - shiftedWeight μ j)).prod • v := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih,
      LinearMap.map_smul, cartan_eval D μ v h, mul_smul]
    rw [← mul_smul, ← mul_smul, mul_comm]

private theorem lowerer_eq_partial (h : LeviHighest D μ v) (i : Fin (n + 1)) :
    lowerer D i v = partialLowerer D μ v (shiftedWeight μ i) i (Finset.Ioi i) := by
  simp only [lowerer, partialLowerer, LinearMap.sum_apply, mul_apply_eq_comp]
  apply Finset.sum_congr rfl
  intro S _
  rw [← pathWord_eq_zip, cartan_list_eval D μ v h, sort_prod, LinearMap.map_smul]

-- The two disjoint sums correspond to omitting or using the least vertex j.
private theorem partial_insert (t : Complex) (i j : Fin (n + 1))
    (U : Finset (Fin (n + 1))) (hmin : ∀ k ∈ U, j < k) :
    partialLowerer D μ v t i (insert j U) =
      (t - shiftedWeight μ j) • partialLowerer D μ v t i U +
        E D j i (partialLowerer D μ v t j U) := by
  classical
  have hn : j ∉ U := fun h => (lt_irrefl j) (hmin j h)
  have hd : Disjoint U.powerset (U.powerset.image (insert j)) := by
    refine Finset.disjoint_left.mpr ?_
    intro S hS hI
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hI
    exact hn (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))
  have hinj : Set.InjOn (insert j) (↑(U.powerset) : Set (Finset (Fin (n + 1)))) := by
    intro S hS T hT hEq
    have hs : j ∉ S := fun h => hn (Finset.mem_powerset.mp hS h)
    have ht : j ∉ T := fun h => hn (Finset.mem_powerset.mp hT h)
    simpa only [Finset.erase_insert hs, Finset.erase_insert ht] using
      congrArg (fun A : Finset (Fin (n + 1)) => A.erase j) hEq
  simp only [partialLowerer, Finset.powerset_insert, Finset.sum_union hd,
    Finset.sum_image hinj, Finset.smul_sum, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    have hs : j ∉ S := fun h => hn (Finset.mem_powerset.mp hS h)
    have he : insert j U \ S = insert j (U \ S) := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hk : k = j <;> simp [hk, hs]
    rw [he, Finset.prod_insert (fun h => hn (Finset.mem_sdiff.mp h).1), mul_smul]
  · apply Finset.sum_congr rfl
    intro S hS
    have he : insert j U \ insert j S = U \ S := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hk : k = j <;> simp [hk, hn]
    have hs : j ∉ S := fun h => hn (Finset.mem_powerset.mp hS h)
    have hsort : (insert j S).sort = j :: S.sort :=
      Finset.sort_insert (s := S) (· ≤ ·) (fun k hk => (hmin k (Finset.mem_powerset.mp hS hk)).le) hs
    rw [he, hsort, pathWord, mul_apply_eq_comp, LinearMap.map_smul]

private theorem root_lie (a b i j : Fin (n + 2)) :
    ⁅root D a b, root D i j⁆ =
      (if b = i then root D a j else 0) - (if j = a then root D i b else 0) := by
  rw [← LieHom.map_lie, Matrix.lie_single_single, one_mul, map_sub]
  split_ifs <;> simp [*]

private theorem E_lie (a b i j : Fin (n + 1)) :
    ⁅E D a b, E D i j⁆ =
      (if b = i then E D a j else 0) - (if j = a then E D i b else 0) := by
  simpa only [Fin.castSucc_inj] using root_lie D a.castSucc b.castSucc i.castSucc j.castSucc

private theorem E_bottom_lie (a b i : Fin (n + 1)) :
    ⁅E D a b, bottom D i⁆ = -(if i = a then bottom D b else 0) := by
  simpa only [Fin.castSucc_inj, Fin.castSucc_ne_last, ite_false, zero_sub] using
    root_lie D a.castSucc b.castSucc (Fin.last (n + 1)) i.castSucc

private theorem apply_mul_swap (A B : Module.End Complex V) (w : V) :
    A (B w) = B (A w) + ⁅A, B⁆ w := by
  change A (B w) = B (A w) + (A * B - B * A) w
  simp only [LinearMap.sub_apply, mul_apply_eq_comp]
  abel

private theorem positive_path_tail (h : LeviHighest D μ v) {a b : Fin (n + 1)}
    (hab : a < b) (L : List (Fin (n + 1))) (hL : ∀ j ∈ L, b < j)
    (i : Fin (n + 1)) :
    E D a b (pathWord D i L v) =
      if i = a then -(pathWord D b L v) else 0 := by
  induction L generalizing i with
  | nil =>
    rw [pathWord, apply_mul_swap, E_bottom_lie, h.2 a b hab]
    by_cases hi : i = a <;> simp [hi, pathWord]
  | cons j L ih =>
    have hbj := hL j (List.mem_cons_self ..)
    have htail : ∀ k ∈ L, b < k := fun k hk => hL k (List.mem_cons_of_mem j hk)
    have hj : j ≠ a := (hab.trans hbj).ne'
    simp only [pathWord, mul_apply_eq_comp]
    rw [apply_mul_swap, ih htail j, ite_eq_right hj, E_lie, ite_eq_right hbj.ne]
    by_cases hi : i = a <;> simp [hi]

private theorem diag_path_tail (h : LeviHighest D μ v) (q : Fin (n + 1))
    (L : List (Fin (n + 1))) (hq : q ∉ L) (i : Fin (n + 1)) :
    E D q q (pathWord D i L v) =
      ((μ q : Complex) - (if i = q then 1 else 0)) • pathWord D i L v := by
  induction L generalizing i with
  | nil =>
    rw [pathWord, apply_mul_swap, E_bottom_lie, show E D q q v = _ from h.1 q]
    by_cases hi : i = q
    · simp [hi, sub_smul]
      abel
    · simp [hi]
  | cons j L ih =>
    have hj : j ≠ q := by
      intro e
      subst j
      exact hq (List.mem_cons_self ..)
    have htail : q ∉ L := fun hm => hq (List.mem_cons_of_mem j hm)
    simp only [pathWord, mul_apply_eq_comp]
    rw [apply_mul_swap, ih htail j, ite_eq_right hj, E_lie, ite_eq_right (Ne.symm hj)]
    by_cases hi : i = q
    · subst i
      simp [map_smul, sub_smul]
      abel
    · simp [hi, map_smul]

private theorem positive_partial_tail (h : LeviHighest D μ v) {a b : Fin (n + 1)}
    (hab : a < b) (t : Complex) (i : Fin (n + 1)) (U : Finset (Fin (n + 1)))
    (hU : ∀ j ∈ U, b < j) :
    E D a b (partialLowerer D μ v t i U) =
      if i = a then -(partialLowerer D μ v t b U) else 0 := by
  simp only [partialLowerer, map_sum, map_smul]
  split_ifs with hi
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    rw [positive_path_tail D μ v h hab (S.sort (· ≤ ·))
      (fun j hj => hU j (Finset.mem_powerset.mp hS (by simpa only [Finset.mem_sort] using hj))) i, ite_eq_left hi,
      smul_neg]
  · apply Finset.sum_eq_zero
    intro S hS
    rw [positive_path_tail D μ v h hab (S.sort (· ≤ ·))
      (fun j hj => hU j (Finset.mem_powerset.mp hS (by simpa only [Finset.mem_sort] using hj))) i, ite_eq_right hi,
      smul_zero]

private theorem diag_partial_tail (h : LeviHighest D μ v) (q : Fin (n + 1))
    (t : Complex) (i : Fin (n + 1)) (U : Finset (Fin (n + 1))) (hq : q ∉ U) :
    E D q q (partialLowerer D μ v t i U) =
      ((μ q : Complex) - (if i = q then 1 else 0)) • partialLowerer D μ v t i U := by
  simp only [partialLowerer, map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [diag_path_tail D μ v h q (S.sort (· ≤ ·))
    (fun hm => hq (Finset.mem_powerset.mp hS (by simpa only [Finset.mem_sort] using hm))) i,
    ← mul_smul, ← mul_smul, mul_comm]

private theorem commute_E (a b j i : Fin (n + 1)) (hr : b ≠ j) (hc : i ≠ a) (w : V) :
    E D a b (E D j i w) = E D j i (E D a b w) := by
  rw [apply_mul_swap, E_lie]
  simp [hr, hc]

-- At the adjacent pair, the suffix starting at b lowers its b-weight by one.
private theorem positive_partial_at_start (h : LeviHighest D μ v) {a b : Fin (n + 1)}
    (hab : a.val + 1 = b.val) (t : Complex) (U : Finset (Fin (n + 1)))
    (hU : ∀ j ∈ U, b < j) :
    E D a b (partialLowerer D μ v t a (insert b U)) =
      (shiftedWeight μ a - t) • partialLowerer D μ v t b U := by
  have hlt : a < b := by omega
  have hshift : (b.val : Complex) = (a.val : Complex) + 1 := by exact_mod_cast hab.symm
  have ha : a ∉ U := fun ha => (hlt.trans (hU a ha)).false
  have hb : b ∉ U := fun hb => (hU b hb).false
  rw [partial_insert D μ v t a b U hU, map_add, map_smul,
    positive_partial_tail D μ v h hlt t a U hU, ite_eq_left rfl,
    apply_mul_swap, positive_partial_tail D μ v h hlt t b U hU, ite_eq_right hlt.ne',
    map_zero, zero_add, E_lie, ite_eq_left rfl, ite_eq_left rfl, LinearMap.sub_apply,
    diag_partial_tail D μ v h a t b U ha, diag_partial_tail D μ v h b t b U hb,
    ite_eq_right hlt.ne', ite_eq_left rfl, smul_neg, ← sub_smul, ← neg_smul, ← add_smul]
  congr 1
  simp only [shiftedWeight, hshift]
  ring

private theorem positive_partial_after_start (h : LeviHighest D μ v) {a b i : Fin (n + 1)}
    (hab : a.val + 1 = b.val) (hi : i < a) (t : Complex) (U : Finset (Fin (n + 1)))
    (hU : ∀ j ∈ U, b < j) :
    E D a b (partialLowerer D μ v t i (insert a (insert b U))) = 0 := by
  have hlt : a < b := by omega
  have hmin : ∀ j ∈ insert b U, a < j := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hlt
    · exact hlt.trans (hU j hj)
  rw [partial_insert D μ v t i a _ hmin, map_add, map_smul,
    commute_E D a b a i hlt.ne' hi.ne, positive_partial_at_start D μ v h hab t U hU,
    partial_insert D μ v t i b U hU, map_add, map_smul,
    positive_partial_tail D μ v h hlt t i U hU, ite_eq_right hi.ne, smul_zero, zero_add,
    apply_mul_swap, positive_partial_tail D μ v h hlt t b U hU, ite_eq_right hlt.ne',
    map_zero, zero_add, E_lie, ite_eq_left rfl, ite_eq_right hi.ne, sub_zero, ← map_smul, ← map_add, ← add_smul]
  simp [sub_add_sub_cancel]

-- Remove the common initial part of the two paths, one least vertex at a time.
private theorem positive_partial_pair (h : LeviHighest D μ v) {a b : Fin (n + 1)}
    (hab : a.val + 1 = b.val) (t : Complex) (U : Finset (Fin (n + 1)))
    (ha : a ∈ U) (hb : b ∈ U) (i : Fin (n + 1)) (hi : i < a)
    (hiU : ∀ j ∈ U, i < j) :
    E D a b (partialLowerer D μ v t i U) = 0 := by
  have hlt : a < b := by omega
  revert ha hb i hi hiU
  refine Finset.eraseInduction (p := fun U =>
    a ∈ U → b ∈ U → ∀ i < a, (∀ j ∈ U, i < j) →
      E D a b (partialLowerer D μ v t i U) = 0) ?_ U
  intro U ih ha hb i hi hiU
  let hnonempty : U.Nonempty := ⟨a, ha⟩
  let j := U.min' hnonempty
  have hjU : j ∈ U := U.min'_mem hnonempty
  have hmin : ∀ k ∈ U.erase j, j < k :=
    fun k hk => Finset.min'_lt_of_mem_erase_min' U hnonempty hk
  have hja : j ≤ a := U.min'_le a ha
  by_cases hj : j < a
  · have ha' : a ∈ U.erase j := Finset.mem_erase.mpr ⟨hj.ne', ha⟩
    have hb' : b ∈ U.erase j := Finset.mem_erase.mpr ⟨(hj.trans hlt).ne', hb⟩
    have hi' : ∀ k ∈ U.erase j, i < k :=
      fun k hk => hiU k (Finset.mem_of_mem_erase hk)
    rw [← Finset.insert_erase hjU, partial_insert D μ v t i j _ hmin,
      map_add, map_smul, ih j hjU ha' hb' i hi hi',
      commute_E D a b j i (hj.trans hlt).ne' hi.ne,
      ih j hjU ha' hb' j hj hmin, map_zero, smul_zero, add_zero]
  · have heq : j = a := le_antisymm hja (le_of_not_gt hj)
    have hb' : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hlt.ne', hb⟩
    have htail : ∀ k ∈ (U.erase a).erase b, b < k := by
      intro k hk
      have hk' : k ∈ U.erase a := Finset.mem_of_mem_erase hk
      have hak : a < k := by simpa only [heq] using hmin k (by simpa only [heq] using hk')
      have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
      have hv : k.val ≠ b.val := fun e => hkb (Fin.ext e)
      omega
    have hsplit : insert a (insert b ((U.erase a).erase b)) = U := by
      rw [Finset.insert_erase hb', Finset.insert_erase ha]
    rw [← hsplit]
    exact positive_partial_after_start D μ v h hab hi t _ htail

private theorem ioi_of_adjacent {a b : Fin (n + 1)} (hab : a.val + 1 = b.val) :
    Finset.Ioi a = insert b (Finset.Ioi b) := by
  ext j
  simp only [Finset.mem_Ioi, Finset.mem_insert]
  have heq : j = b ↔ j.val = b.val := Fin.ext_iff
  rw [heq]
  omega

private theorem positive_lowerer_adjacent (h : LeviHighest D μ v)
    (i a b : Fin (n + 1)) (hab : a.val + 1 = b.val) :
    E D a b (lowerer D i v) = 0 := by
  have hlt : a < b := by omega
  rw [lowerer_eq_partial D μ v h]
  rcases lt_trichotomy i a with hi | rfl | hi
  · exact positive_partial_pair D μ v h hab _ _
      (Finset.mem_Ioi.mpr hi) (Finset.mem_Ioi.mpr (hi.trans hlt)) i hi
      (fun _ hj => Finset.mem_Ioi.mp hj)
  · rw [ioi_of_adjacent hab, positive_partial_at_start D μ v h hab _ _
      (fun _ hj => Finset.mem_Ioi.mp hj), sub_self, zero_smul]
  · have hbi : b ≤ i := by omega
    rw [positive_partial_tail D μ v h hlt _ i _
      (fun _ hj => hbi.trans_lt (Finset.mem_Ioi.mp hj)), ite_eq_right hi.ne']

private theorem positive_of_adjacent (w : V)
    (h : ∀ a b : Fin (n + 1), a.val + 1 = b.val → E D a b w = 0)
    (a b : Fin (n + 1)) (hab : a < b) : E D a b w = 0 := by
  induction hd : b.val - a.val using Nat.strong_induction_on generalizing a b with
  | ind d ih =>
    by_cases hb : a.val + 1 = b.val
    · exact h a b hb
    · let c : Fin (n + 1) := ⟨a.val + 1, by omega⟩
      have hc : c.val = a.val + 1 := rfl
      have hac : a < c := by omega
      have hcb : c < b := by omega
      have hcw := ih (b.val - c.val) (by omega) c b hcb rfl
      have haw := h a c hc.symm
      have hroot : ⁅E D a c, E D c b⁆ = E D a b := by
        rw [E_lie, ite_eq_left rfl, ite_eq_right hab.ne', sub_zero]
      rw [← hroot]
      change (E D a c * E D c b - E D c b * E D a c) w = 0
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, hcw, haw, map_zero, sub_zero]

/--
The explicit branching construction in the step leading to the article's
equation (1) uses Molev's highest lines. Here we verify the positive-root
conclusion of Lemma 2.5 for the lowerer in (2.10)
(arXiv:math/0211289v2, pp. 10–11).

Molev derives Lemma 2.5 from the projector identity (2.15). We use the matrix
unit brackets and the polynomial sum from (2.10) directly. For adjacent
indices a and b, the suffix starting at b lowers the b-weight by one. This
makes the diagonal commutator contribute the difference of shifted weights.
If i precedes a, the two splits give the same root word with opposite
coefficients. All positive roots follow by taking brackets of adjacent ones.
-/
theorem preservesHighest (h : LeviHighest D μ v) (i a b : Fin (n + 1)) (hab : a < b) :
    root D a.castSucc b.castSucc (lowerer D i v) = 0 :=
  positive_of_adjacent D (lowerer D i v) (positive_lowerer_adjacent D μ v h i) a b hab

end

end MolevLowererDetail

theorem MolevNormalizedLowererHighestness : (
∀ {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (D : MolevLowererDetail.MatrixAction n V) (μ : Fin (n + 1) → Int) (v : V),
  MolevLowererDetail.LeviHighest D μ v →
  ∀ i a b : Fin (n + 1), a < b →
    MolevLowererDetail.root D a.castSucc b.castSucc (MolevLowererDetail.lowerer D i v) = 0
) :=
(by
  intro n V _ _ D μ v h i a b hab
  exact MolevLowererDetail.preservesHighest D μ v h i a b hab)

namespace BranchingPrerequisiteTypes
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

-- Lemma 2.5, positive-root condition for the lowerer. Weight is already
-- verified independently in the cyclic frame by interlacing_lowering_diagonal.
def MolevNormalizedLowererHighestnessType :=
  ∀ (D : MatrixAction n V) (μ : Fin (n + 1) → Int) (v : V),
    LeviHighest D μ v →
    ∀ (i a b : Fin (n + 1)), a < b → root D a.castSucc b.castSucc (lowerer D i v) = 0

-- Equation (2.22), on a highest-weight module generated by the displayed vector.
def MolevCapelliScalarActionType :=
  ∀ (D : MatrixAction n V) (γ : Fin (n + 2) → Int) (top : V),
    (∀ i, root D i i top = (γ i : Complex) • top) →
    (∀ i j, i < j → root D i j top = 0) →
    (∀ W : Submodule Complex V, top ∈ W →
      (∀ i j (v : V), v ∈ W → root D i j v ∈ W) → W = ⊤) →
    ∀ (u : Complex) (v : V), capelli D u v =
      (∏ j : Fin (n + 2), (u + (γ j : Complex) - (j.val : Complex))) • v

-- First identity of (2.25). The Cartan substitution is scalar on v.
def MolevCapelliRaiseLowerEvaluationType :=
  ∀ (D : MatrixAction n V) (μ : Fin (n + 1) → Int) (v : V),
    Antitone μ → LeviHighest D μ v →
    ∀ i : Fin (n + 1),
      capelli D (1 - ((μ i : Complex) - (i.val : Complex))) v =
        (-1 : Complex) ^ (n + 1) • raiser D i (lowerer D i v)

end
end BranchingPrerequisiteTypes

example {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V] :
    BranchingPrerequisiteTypes.MolevNormalizedLowererHighestnessType (n := n) (V := V) :=
  MolevNormalizedLowererHighestness (n := n) (V := V)
