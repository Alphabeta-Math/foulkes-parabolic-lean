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

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
Adapted from TauCeti/Data/List/ProdOfFn.lean
Tau Ceti revision 4015761eda3b1a2376b3fc5193ff0e3f5e4c707f (Apache-2.0).
Checked as local source under the pinned toolchain. The compatibility copy
uses local names and retains the declarations needed for the application.
-/

namespace List

section

/-- The product of a word, split around two adjacent letters: the letters before them, the two
letters, and the letters after them. -/
theorem branchingCapelli_prod_ofFn_eq_take_mul_mul_drop {M : Type*} [Monoid M] {k : ℕ} (g : Fin k → M)
    {i i' : Fin k} (hi : (i : ℕ) + 1 = i') :
    (ofFn g).prod = ((ofFn g).take i).prod * (g i * g i') * ((ofFn g).drop (i' + 1)).prod := by
  have hi₁ : (i : ℕ) < (ofFn g).length := by simp
  have hi₂ : (i : ℕ) + 1 < (ofFn g).length := by simp [hi]
  conv_lhs => rw [← take_append_drop i (ofFn g), drop_eq_getElem_cons hi₁,
    drop_eq_getElem_cons hi₂]
  simp [hi, mul_assoc]

/-- If two words `f` and `g` agree away from two adjacent positions `i` and `i + 1`, the product of
`f` is the product of the letters of `g` before `i`, times `f i * f (i + 1)`, times the product of
the letters of `g` after `i + 1`. -/
theorem branchingCapelli_prod_ofFn_eq_take_mul_mul_drop_of_eq {M : Type*} [Monoid M] {k : ℕ} (f g : Fin k → M)
    {i i' : Fin k} (hi : (i : ℕ) + 1 = i') (hfg : ∀ j, j ≠ i → j ≠ i' → f j = g j) :
    (ofFn f).prod = ((ofFn g).take i).prod * (f i * f i') * ((ofFn g).drop (i' + 1)).prod := by
  rw [branchingCapelli_prod_ofFn_eq_take_mul_mul_drop f hi]
  have ht : (ofFn f).take i = (ofFn g).take i := by
    refine ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [length_take, length_ofFn, lt_min_iff] at hj
    simpa only [getElem_take, List.getElem_ofFn] using
      hfg ⟨j, hj.2⟩ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
  have hd : (ofFn f).drop (i' + 1) = (ofFn g).drop (i' + 1) := by
    refine ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [length_drop, length_ofFn] at hj
    simpa only [getElem_drop, List.getElem_ofFn] using
      hfg ⟨i'.val + 1 + j, by omega⟩ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
  rw [ht, hd]


end

end List

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
Adapted from TauCeti/GroupTheory/Perm/Basic.lean
Tau Ceti revision 4015761eda3b1a2376b3fc5193ff0e3f5e4c707f (Apache-2.0).
Checked as local source under the pinned toolchain. The compatibility copy
uses local names and retains the declarations needed for the application.
-/

namespace TauCeti

section

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A signed permutation sum vanishes if its summand is invariant under a fixed transposition.
This pairs each ordering with its translate by that odd involution. -/
theorem branchingCapelli_sum_sign_smul_eq_zero_of_mul_swap {M : Type*} [AddCommGroup M]
    (F : Perm α → M) (i j : α) (hij : i ≠ j)
    (hF : ∀ σ, F (σ * Equiv.swap i j) = F σ) : ∑ σ : Perm α, σ.sign • F σ = 0 := by
  refine Finset.sum_involution (fun σ _ ↦ σ * Equiv.swap i j) (fun σ _ ↦ ?_)
    (fun σ _ _ ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) (fun σ _ ↦ by simp [mul_assoc])
  · rw [hF, Perm.sign_mul, Perm.sign_swap hij]
    simp [Units.smul_def]
  · rw [Ne, mul_eq_left, swap_eq_one_iff]
    exact hij


/-- Expansion of a signed sum over the permutations of `Fin (n + 1)` along the entry moved to the
front: rearranging `w` by all permutations is the same as moving each entry `w j` to the front,
with sign `(-1) ^ j`, followed by all rearrangements of the remaining entries `j.removeNth w`.
This is the expansion of an alternatization along the entry placed in its first argument. -/
theorem branchingCapelli_sum_sign_smul_comp_eq_sum_cons_removeNth {α M : Type*} [AddCommGroup M] {n : ℕ}
    (g : (Fin (n + 1) → α) → M) (w : Fin (n + 1) → α) :
    ∑ σ : Perm (Fin (n + 1)), sign σ • g (w ∘ σ) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        ∑ τ : Perm (Fin n), sign τ • g (Fin.cons (w j) (j.removeNth w ∘ τ)) := by
  cases n with
  | zero =>
    -- Both permutation groups are trivial and `Fin.cons (w 0) (Fin.removeNth 0 w) = w`.
    have h1 : ∀ σ : Perm (Fin (0 + 1)), σ = 1 := fun σ => Equiv.ext fun i => Fin.ext (by omega)
    rw [Fintype.sum_eq_single 1 (fun σ hσ => (hσ (h1 σ)).elim), Fin.sum_univ_one,
      Fintype.sum_eq_single 1 (fun σ hσ => (hσ (Subsingleton.elim _ _)).elim)]
    simp only [Perm.sign_one, Perm.coe_one, Function.comp_id, one_smul, Fin.val_zero, pow_zero]
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  | succ n =>
  -- Reindex by Mathlib's `decomposeFin'`: `decomposeFin'Symm j τ` sends `0` to `j` and `m.succ`
  -- to `j.succAbove (τ m)`, so it rearranges `w` into `Fin.cons (w j) (j.removeNth w ∘ τ)`,
  -- and its sign is `(-1) ^ j * sign τ`.
  simp_rw [Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv decomposeFin'.symm _ _ fun ⟨j, τ⟩ => ?_
  have hcomp : w ∘ decomposeFin'Symm j τ = Fin.cons (w j) (j.removeNth w ∘ τ) := by
    funext m
    cases m using Fin.cases <;> simp [Fin.removeNth]
  rw [decomposeFin'_symm, hcomp, sign_decomposeFin'Symm, mul_smul]
  simp [Units.smul_def]

/-- Expansion of a signed sum over the permutations of `Fin (n + 1)` along the entry moved to an
arbitrary slot `p`: rearranging `w` by all permutations is, up to the sign `(-1) ^ p`, the same as
inserting each entry `w j` at `p`, with sign `(-1) ^ j`, into all rearrangements of the remaining
entries `j.removeNth w`. -/
theorem branchingCapelli_sum_sign_smul_comp_eq_sum_insertNth_removeNth {α M : Type*} [AddCommGroup M] {n : ℕ}
    (g : (Fin (n + 1) → α) → M) (w : Fin (n + 1) → α) (p : Fin (n + 1)) :
    ∑ σ : Perm (Fin (n + 1)), sign σ • g (w ∘ σ) =
      (-1 : ℤ) ^ (p : ℕ) • ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        ∑ τ : Perm (Fin n), sign τ • g (p.insertNth (w j) (j.removeNth w ∘ τ)) := by
  -- Precomposing with `p.cycleRange` moves the front slot to `p` and costs the sign `(-1) ^ p`.
  have h := branchingCapelli_sum_sign_smul_comp_eq_sum_cons_removeNth (fun u => g (u ∘ p.cycleRange)) w
  simp only [Function.comp_assoc, Fin.cons_comp_cycleRange] at h
  rw [← h, ← Fintype.sum_equiv (Equiv.mulRight p.cycleRange)
    (fun σ => sign (σ * p.cycleRange) • g (w ∘ ⇑(σ * p.cycleRange))) _ fun σ => rfl]
  simp only [Perm.sign_mul, Fin.sign_cycleRange, Perm.coe_mul, mul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_comm, Units.smul_def ((-1) ^ (p : ℕ))]
  simp

end

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
Adapted from TauCeti/Algebra/BigOperators/Ring/List.lean
Tau Ceti revision 4015761eda3b1a2376b3fc5193ff0e3f5e4c707f (Apache-2.0).
Checked as local source under the pinned toolchain. The compatibility copy
uses local names and retains the declarations needed for the application.
-/

namespace TauCeti

section

variable {A : Type*} [NonAssocSemiring A] [IsLeftCancelAdd A]

/-- **The Leibniz rule for an ordered product.** On a semiring `A` with cancellative addition, a
map `δ` with `δ (a * b) = δ a * b + a * δ b` sends the product `f 0 * (f 1 * ⋯ * f (n - 1))`,
bracketed to the right as `List.prod` does, to the sum over `k` of the same product with its
`k`-th factor replaced by `δ (f k)`. For `n = 0` this says `δ 1 = 0`. The semiring need be neither
commutative nor associative, and `δ` need not be additive. -/
theorem branchingCapelli_map_prod_ofFn_of_leibniz (δ : A → A) (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    {n : ℕ} (f : Fin n → A) :
    δ (List.ofFn f).prod = ∑ k, (List.ofFn (Function.update f k (δ (f k)))).prod := by
  induction n with
  | zero => simpa using hδ 1 1
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, hδ, ih, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · simp only [List.ofFn_succ, List.prod_cons, Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero _)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero k).symm]
      congr 3
      funext i
      simp only [Function.update_apply, Fin.succ_inj]


end

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
Adapted from TauCeti/LinearAlgebra/Matrix/Determinant/Column.lean
Tau Ceti revision 4015761eda3b1a2376b3fc5193ff0e3f5e4c707f (Apache-2.0).
Checked as local source under the pinned toolchain. The compatibility copy
uses local names and retains the declarations needed for the application.
-/

namespace Matrix

section

open Equiv Equiv.Perm

variable {R : Type*} [Ring R] {n : ℕ}

/-- The signed Leibniz sum in which each product is taken in increasing column order: the
alternatization, in the rows, of the ordered product of the diagonal entries. -/
def branchingCapelli_columnDet (A : Matrix (Fin n) (Fin n) R) : R :=
  ((MultilinearMap.mkPiAlgebraFin ℤ n R).compLinearMap
    fun j => LinearMap.proj (R := ℤ) (φ := fun _ : Fin n => R) j).alternatization (of.symm A)

/-- The Leibniz formula for the column determinant, with the product taken in list order. -/
theorem branchingCapelli_columnDet_apply (A : Matrix (Fin n) (Fin n) R) :
    A.branchingCapelli_columnDet = ∑ σ : Perm (Fin n), sign σ • (List.ofFn fun j => A (σ j) j).prod := by
  rw [branchingCapelli_columnDet, MultilinearMap.alternatization_apply]
  simp [MultilinearMap.mkPiAlgebraFin_apply]


/-- The empty column determinant is one. -/
@[simp] theorem branchingCapelli_columnDet_fin_zero (A : Matrix (Fin 0) (Fin 0) R) : A.branchingCapelli_columnDet = 1 := by
  simp [branchingCapelli_columnDet_apply]


/-- The column determinant vanishes when two distinct rows agree. -/
theorem branchingCapelli_columnDet_eq_zero_of_row_eq (A : Matrix (Fin n) (Fin n) R) {i j : Fin n}
    (hij : i ≠ j) (h : A i = A j) : A.branchingCapelli_columnDet = 0 :=
  AlternatingMap.map_eq_zero_of_eq _ A h hij

/-- For matrices agreeing off two adjacent columns, comparing the ordered two-row minors in
those columns suffices to compare the column determinants, with the same integer multiplier. -/
theorem branchingCapelli_columnDet_eq_zsmul_of_adjacent (A B : Matrix (Fin n) (Fin n) R) (c : ℤ)
    {i j : Fin n} (hij : i.val + 1 = j.val)
    (hcols : ∀ r k, k ≠ i → k ≠ j → A r k = B r k)
    (hpair : ∀ r s, r ≠ s → A r i * A s j - A s i * A r j =
      c • (B r i * B s j - B s i * B r j)) : A.branchingCapelli_columnDet = c • B.branchingCapelli_columnDet := by
  rw [branchingCapelli_columnDet_apply, branchingCapelli_columnDet_apply, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [smul_comm c, ← smul_sub]
  refine TauCeti.branchingCapelli_sum_sign_smul_eq_zero_of_mul_swap _ i j (by simp [Fin.ext_iff]; omega) ?_
  intro σ
  let a (τ : Perm (Fin n)) (k : Fin n) := A (τ k) k
  let b (τ : Perm (Fin n)) (k : Fin n) := B (τ k) k
  let τ := σ * Equiv.swap i j
  have hfix k (hi : k ≠ i) (hj : k ≠ j) : τ k = σ k := by
    simp [τ, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hB k hi hj : b σ k = a σ k := (hcols _ _ hi hj).symm
  -- Split every product at the adjacent columns, with the same outer factors from `a σ`.
  have hsplit (f : Fin n → R) (hf : ∀ k, k ≠ i → k ≠ j → f k = a σ k) :=
    List.branchingCapelli_prod_ofFn_eq_take_mul_mul_drop_of_eq f (a σ) hij hf
  rw [hsplit (a τ) (fun k hi hj ↦ by simp [a, hfix k hi hj]),
    hsplit (b τ) (fun k hi hj ↦ by simpa [b, hfix k hi hj] using hB k hi hj),
    hsplit (a σ) (fun _ _ _ ↦ rfl), hsplit (b σ) hB]
  have hmiddle : A (σ j) i * A (σ i) j - c • (B (σ j) i * B (σ i) j) =
      A (σ i) i * A (σ j) j - c • (B (σ i) i * B (σ j) j) := by
    have h := hpair (σ i) (σ j) (σ.injective.ne (by simp [Fin.ext_iff]; omega))
    rw [smul_sub] at h
    linear_combination (norm := abel) h.symm
  simpa only [a, b, τ, Equiv.Perm.mul_apply, swap_apply_left, swap_apply_right,
    mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] using
    congrArg (fun x ↦ ((List.ofFn (a σ)).take i).prod * x *
      ((List.ofFn (a σ)).drop (j + 1)).prod) hmiddle


/-- Expanding along the last column puts the selected entry on the right of its minor. -/
theorem branchingCapelli_columnDet_succ_column_last (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.branchingCapelli_columnDet = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (n - i.val) •
      ((A.submatrix i.succAbove Fin.castSucc).branchingCapelli_columnDet * A i (Fin.last n)) := by
  have h := TauCeti.branchingCapelli_sum_sign_smul_comp_eq_sum_insertNth_removeNth
    (fun u : Fin (n + 1) → Fin (n + 1) => (List.ofFn fun j => A (u j) j).prod) id (Fin.last n)
  simp only [Fin.val_last, Function.id_comp] at h
  rw [branchingCapelli_columnDet_apply, h]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  have hsign : (-1 : ℤ) ^ n * (-1 : ℤ) ^ i.val = (-1 : ℤ) ^ (n - i.val) := by
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have hcast : ((n - i.val : ℕ) : ℤ) = (n : ℤ) - i.val := Nat.cast_sub hi
    simp only [← Int.coe_negOnePow_natCast, ← Units.val_mul, ← Int.negOnePow_sub, hcast]
  rw [hsign]
  simp only [List.ofFn_succ', List.prod_concat, Fin.insertNth_last', Fin.snoc_castSucc,
    Fin.snoc_last, branchingCapelli_columnDet_apply, Fin.removeNth, id_eq,
    submatrix_apply, Function.comp_apply, Finset.sum_mul, Units.smul_def, smul_mul_assoc]

/-- If the strictly upper entries kill a vector and each diagonal entry acts on it by a
scalar, the column determinant acts on it by the product of the diagonal scalars. -/
theorem branchingCapelli_columnDet_smul_of_upper_smul_eq_zero {S M : Type*} [CommMonoid S]
    [AddCommGroup M] [Module R M] [MulAction S M] [SMulCommClass R S M]
    (A : Matrix (Fin n) (Fin n) R) (v : M) (c : Fin n → S)
    (hupper : ∀ i j, i < j → A i j • v = 0) (hdiag : ∀ i, A i i • v = c i • v) :
    A.branchingCapelli_columnDet • v = (∏ i, c i) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- On `v`, only the bottom entry of the last column contributes.
    rw [branchingCapelli_columnDet_succ_column_last, Finset.sum_smul, Finset.sum_eq_single (Fin.last n)]
    · simp only [Fin.val_last, Nat.sub_self, pow_zero, one_smul, Fin.succAbove_last,
        mul_smul, hdiag]
      have hprefix := ih (A.submatrix Fin.castSucc Fin.castSucc) (c ∘ Fin.castSucc)
        (fun i j hij => hupper i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
        (fun i => hdiag i.castSucc)
      rw [smul_comm, hprefix, ← mul_smul, Fin.prod_univ_castSucc]
      simp only [Function.comp_apply, mul_comm]
    · intro i _ hi
      rw [smul_assoc, mul_smul, hupper i _ (Fin.lt_last_iff_ne_last.mpr hi), smul_zero,
        smul_zero]
    · simp


end

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
Adapted from TauCeti/Algebra/Lie/GeneralLinear/QuantumMinor/Basic.lean
Tau Ceti revision 4015761eda3b1a2376b3fc5193ff0e3f5e4c707f (Apache-2.0).
Checked as local source under the pinned toolchain. The compatibility copy
uses local names and retains the declarations needed for the application.
-/

namespace Matrix

section

open Equiv Equiv.Perm

variable {ι K A : Type*} [DecidableEq ι] [CommRing K] [Ring A] [Algebra K A] {n : ℕ}

/-- The column-ordered quantum minor with rows `a`, columns `b` and spectral parameter `u`.
In a nonempty minor the first factor in each Leibniz term uses `u`, and the last uses
`u - (n - 1)`. -/
def branchingCapelli_quantumMinor (E : Matrix ι ι A) (u : K) (a b : Fin n → ι) : A :=
  (of fun i j => (if a i = b j then algebraMap K A (u - (j.val : K)) else 0) +
    E (a i) (b j)).branchingCapelli_columnDet

/-- A quantum minor is the column determinant of the matrix of branchingCapelli_shifted entries. -/
theorem branchingCapelli_quantumMinor_eq_columnDet (E : Matrix ι ι A) (u : K) (a b : Fin n → ι) :
    E.branchingCapelli_quantumMinor u a b =
      (of fun i j => (if a i = b j then algebraMap K A (u - (j.val : K)) else 0) +
        E (a i) (b j)).branchingCapelli_columnDet :=
  (rfl)

/-- A quantum minor with a repeated row index vanishes. -/
theorem branchingCapelli_quantumMinor_eq_zero_of_not_injective_left (E : Matrix ι ι A) (u : K) (a b : Fin n → ι)
    (h : ¬ Function.Injective a) : E.branchingCapelli_quantumMinor u a b = 0 := by
  obtain ⟨i, j, ha, hij⟩ := Function.not_injective_iff.mp h
  rw [branchingCapelli_quantumMinor_eq_columnDet]
  apply branchingCapelli_columnDet_eq_zero_of_row_eq _ hij
  funext l
  simp [ha]

end

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
Adapted from TauCeti/Algebra/Lie/GeneralLinear/QuantumMinor/Alternating.lean
Tau Ceti revision 4015761eda3b1a2376b3fc5193ff0e3f5e4c707f (Apache-2.0).
Checked as local source under the pinned toolchain. The compatibility copy
uses local names and retains the declarations needed for the application.
-/

namespace Matrix

section

open Equiv Equiv.Perm

variable {ι K A : Type*} [DecidableEq ι] [CommRing K] [Ring A] [Algebra K A]

/-- A family of elements whose ring commutators are those of the general linear matrix units:
`E a b * E c d - E c d * E a b = δ_{bc} E a d - δ_{da} E c b`. -/
def branchingCapelli_HasMatrixUnitLieRelations (E : Matrix ι ι A) : Prop :=
  ∀ a b c d, E a b * E c d - E c d * E a b =
    (if b = c then E a d else 0) - (if d = a then E c b else 0)

/-- The entrywise characterization of the matrix-unit relations. -/
theorem branchingCapelli_hasMatrixUnitLieRelations_iff {E : Matrix ι ι A} : E.branchingCapelli_HasMatrixUnitLieRelations ↔
    ∀ a b c d, E a b * E c d - E c d * E a b =
      (if b = c then E a d else 0) - (if d = a then E c b else 0) :=
  (Iff.rfl)


attribute [local instance 100] LieRing.ofAssociativeRing

-- Only used to compare the two positions in a Leibniz product.
private def branchingCapelli_shifted (E : Matrix ι ι A) (s : K) (a b : ι) : A :=
  (if a = b then algebraMap K A s else 0) + E a b

private theorem branchingCapelli_shifted_pair (E : Matrix ι ι A) (hE : E.branchingCapelli_HasMatrixUnitLieRelations)
    (s : K) (a b c d : ι) :
    branchingCapelli_shifted E s a c * branchingCapelli_shifted E (s - 1) b d -
      branchingCapelli_shifted E s b c * branchingCapelli_shifted E (s - 1) a d =
    branchingCapelli_shifted E (s - 1) b d * branchingCapelli_shifted E s a c -
      branchingCapelli_shifted E (s - 1) b c * branchingCapelli_shifted E s a d := by
  have hcentral (u : K) (i j : ι) (x : A) : ⁅(if i = j then algebraMap K A u else 0), x⁆ = 0 := by
    split <;> simp [Commute.lie_eq (Algebra.commutes u x)]
  have hcentral' (u : K) (i j : ι) (x : A) : ⁅x, (if i = j then algebraMap K A u else 0)⁆ = 0 := by
    rw [← lie_skew, hcentral, neg_zero]
  have hcomm : ⁅branchingCapelli_shifted E s a c, branchingCapelli_shifted E (s - 1) b d⁆ = ⁅E a c, E b d⁆ := by
    simp only [branchingCapelli_shifted, add_lie, lie_add, hcentral, hcentral', zero_add]
  have hstep i j : branchingCapelli_shifted E (s - 1) i j = branchingCapelli_shifted E s i j - (if i = j then 1 else 0) := by
    by_cases hij : i = j
    · simp [branchingCapelli_shifted, hij]
      abel
    · simp [branchingCapelli_shifted, hij]
  have hcross : branchingCapelli_shifted E s b c * branchingCapelli_shifted E (s - 1) a d -
      branchingCapelli_shifted E (s - 1) b c * branchingCapelli_shifted E s a d = E a c * E b d - E b d * E a c := by
    rw [hstep b c, hstep a d, hE]
    simp only [mul_sub, sub_mul]
    by_cases hbc : b = c <;> by_cases had : d = a <;>
      simp [hbc, had, eq_comm (a := a) (b := d), eq_comm (a := c) (b := b), branchingCapelli_shifted]
  simp only [Ring.lie_def] at hcomm
  rw [← hcross] at hcomm
  linear_combination (norm := abel) hcomm

-- The matrix of branchingCapelli_shifted entries whose column determinant is the quantum minor.
private def branchingCapelli_shiftedMatrix (E : Matrix ι ι A) (u : K) {n : ℕ} (a b : Fin n → ι) :
    Matrix (Fin n) (Fin n) A :=
  of fun r k ↦ branchingCapelli_shifted E (u - (k.val : K)) (a r) (b k)

-- Unfolding `branchingCapelli_quantumMinor` and `branchingCapelli_shifted` gives the same matrix.
private theorem branchingCapelli_quantumMinor_eq_columnDet_shiftedMatrix (E : Matrix ι ι A) (u : K) {n : ℕ}
    (a b : Fin n → ι) : E.branchingCapelli_quantumMinor u a b = (branchingCapelli_shiftedMatrix E u a b).branchingCapelli_columnDet :=
  branchingCapelli_quantumMinor_eq_columnDet E u a b

-- `branchingCapelli_shifted_pair` for the two-row minor of `branchingCapelli_shiftedMatrix` in the adjacent columns `i, i + 1`.
private theorem branchingCapelli_shiftedMatrix_pair (E : Matrix ι ι A) (hE : E.branchingCapelli_HasMatrixUnitLieRelations)
    (u : K) {n : ℕ} (a b : Fin (n + 1) → ι) (i : Fin n) (r s : Fin (n + 1)) :
    branchingCapelli_shiftedMatrix E u a b r i.castSucc * branchingCapelli_shiftedMatrix E u a b s i.succ -
      branchingCapelli_shiftedMatrix E u a b s i.castSucc * branchingCapelli_shiftedMatrix E u a b r i.succ =
    branchingCapelli_shifted E (u - i.val - 1) (a s) (b i.succ) * branchingCapelli_shifted E (u - i.val) (a r) (b i.castSucc) -
      branchingCapelli_shifted E (u - i.val - 1) (a s) (b i.castSucc) *
        branchingCapelli_shifted E (u - i.val) (a r) (b i.succ) := by
  simp only [branchingCapelli_shiftedMatrix, of_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
    ← sub_sub]
  exact branchingCapelli_shifted_pair E hE (u - i.val) (a r) (a s) (b i.castSucc) (b i.succ)

private theorem branchingCapelli_quantumMinor_comp_swap_right (E : Matrix ι ι A)
    (hE : E.branchingCapelli_HasMatrixUnitLieRelations) (u : K) {n : ℕ} (a b : Fin (n + 1) → ι) (i : Fin n) :
    E.branchingCapelli_quantumMinor u a (b ∘ Equiv.swap i.castSucc i.succ) = -E.branchingCapelli_quantumMinor u a b := by
  simp only [branchingCapelli_quantumMinor_eq_columnDet_shiftedMatrix]
  rw [← neg_one_smul ℤ]
  apply branchingCapelli_columnDet_eq_zsmul_of_adjacent _ _ _ (i := i.castSucc) (j := i.succ) (by simp)
  · intro r k hi hj
    simp [branchingCapelli_shiftedMatrix, swap_apply_of_ne_of_ne hi hj]
  · intro r s _
    rw [branchingCapelli_shiftedMatrix_pair E hE, branchingCapelli_shiftedMatrix_pair E hE, neg_one_smul, neg_sub]
    simp only [Function.comp_apply, swap_apply_left, swap_apply_right]

/-- Permuting the columns of a quantum minor multiplies it by the sign of the permutation. -/
@[simp] theorem branchingCapelli_quantumMinor_comp_perm_right (E : Matrix ι ι A)
    (hE : E.branchingCapelli_HasMatrixUnitLieRelations) (u : K) {n : ℕ} (a b : Fin n → ι) (e : Perm (Fin n)) :
    E.branchingCapelli_quantumMinor u a (b ∘ e) = sign e • E.branchingCapelli_quantumMinor u a b := by
  cases n with
  | zero => rw [Subsingleton.elim e 1]; simp
  | succ n =>
    induction (mclosure_swap_castSucc_succ n).ge (Submonoid.mem_top e) using
      Submonoid.closure_induction_left generalizing b with
    | one => simp
    | mul_left x hx y _ ih =>
      obtain ⟨i, rfl⟩ := hx
      rw [Perm.coe_mul, ← Function.comp_assoc, ih,
        branchingCapelli_quantumMinor_comp_swap_right E hE u a b i, Perm.sign_mul,
        sign_swap i.castSucc_lt_succ.ne]
      simp [Units.smul_def]

private theorem branchingCapelli_quantumMinor_eq_zero_of_adjacent_eq (E : Matrix ι ι A)
    (hE : E.branchingCapelli_HasMatrixUnitLieRelations) (u : K) {n : ℕ} (a b : Fin (n + 1) → ι) (i : Fin n)
    (h : b i.castSucc = b i.succ) : E.branchingCapelli_quantumMinor u a b = 0 := by
  rw [branchingCapelli_quantumMinor_eq_columnDet_shiftedMatrix]
  refine (branchingCapelli_columnDet_eq_zsmul_of_adjacent _ _ 0 (i := i.castSucc) (j := i.succ) (by simp)
    (fun _ _ _ _ ↦ rfl) ?_).trans (zero_smul _ _)
  intro r s _
  rw [branchingCapelli_shiftedMatrix_pair E hE, h, sub_self, zero_smul]

/-- A quantum minor with a repeated column index vanishes. -/
theorem branchingCapelli_quantumMinor_eq_zero_of_not_injective_right (E : Matrix ι ι A)
    (hE : E.branchingCapelli_HasMatrixUnitLieRelations) (u : K) {n : ℕ} (a b : Fin n → ι)
    (h : ¬ Function.Injective b) : E.branchingCapelli_quantumMinor u a b = 0 := by
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp h
  have hn : 2 ≤ n := by omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hn)
    (Fin.cases i fun _ ↦ j) (Fin.castLE_injective hn) (by
      intro x y hxy
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hne hxy).elim
      · exact (hne hxy.symm).elim
      · rfl)
  have h₀ : e 0 = i := he 0
  have h₁ : e 1 = j := he 1
  have hzero := branchingCapelli_quantumMinor_eq_zero_of_adjacent_eq E hE u a (b ∘ e) 0
    (by simpa [Function.comp_apply, h₀, h₁] using heq)
  rw [branchingCapelli_quantumMinor_comp_perm_right E hE] at hzero
  simpa [smul_smul] using congrArg (fun x : A ↦ (sign e)⁻¹ • x) hzero

end

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
Adapted from TauCeti/Algebra/Lie/GeneralLinear/QuantumMinor/Commutator.lean
Tau Ceti revision 4015761eda3b1a2376b3fc5193ff0e3f5e4c707f (Apache-2.0).
Checked as local source under the pinned toolchain. The compatibility copy
uses local names and retains the declarations needed for the application.
-/

namespace Matrix

section

open Equiv Equiv.Perm Function

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι K A : Type*} [DecidableEq ι] [CommRing K] [Ring A] [Algebra K A] {n : ℕ}

/-- The branchingCapelli_shifted entries obey the same adjoint action as the unshifted matrix units: the two
contributions of the spectral scalar cancel. -/
private theorem branchingCapelli_lie_shifted_entry (E : Matrix ι ι A) {p q i j : ι}
    (hE : ⁅E p q, E i j⁆ = (if q = i then E p j else 0) - (if p = j then E i q else 0)) (v : K) :
    ⁅E p q, (if i = j then algebraMap K A v else 0) + E i j⁆ =
      (if q = i then (if p = j then algebraMap K A v else 0) + E p j else 0) -
        (if p = j then (if i = q then algebraMap K A v else 0) + E i q else 0) := by
  have hscalar : ⁅E p q, algebraMap K A v⁆ = 0 := by
    rw [Ring.lie_def, (Algebra.commute_algebraMap_right v (E p q)).eq, sub_self]
  have hz : ⁅E p q, if i = j then algebraMap K A v else 0⁆ = 0 := by
    split_ifs
    · exact hscalar
    · exact lie_zero (L := A) (M := A) _
  rw [lie_add (L := A) (M := A), hz, zero_add, hE]
  by_cases hi : q = i <;> by_cases hj : p = j <;>
    simp [hi, hj, eq_comm, add_sub_add_left_eq_sub]

/-- In one Leibniz term, replacing its `j`-th factor by its bracket is the difference between
changing the row tuple at `σ j` and changing the column tuple at `j`, when those indices match. -/
private theorem branchingCapelli_lie_quantumMinor_summand (E : Matrix ι ι A) {p q : ι}
    (u : K) (a b : Fin n → ι) (σ : Perm (Fin n)) (j : Fin n)
    (hE : ⁅E p q, E (a (σ j)) (b j)⁆ = (if q = a (σ j) then E p (b j) else 0) -
      (if p = b j then E (a (σ j)) q else 0)) :
    let T (k : Fin n) (i l : ι) :=
      (if i = l then algebraMap K A (u - (k.val : K)) else 0) + E i l
    let P (f : Fin n → A) := (List.ofFn f).prod
    P (update (fun k ↦ T k (a (σ k)) (b k)) j ⁅E p q, T j (a (σ j)) (b j)⁆) =
      (if q = a (σ j) then P (fun k ↦ T k (update a (σ j) p (σ k)) (b k)) else 0) -
        (if p = b j then P (fun k ↦ T k (a (σ k)) (update b j q k)) else 0) := by
  intro T P
  let f := fun k ↦ T k (a (σ k)) (b k)
  let l := if q = a (σ j) then T j p (b j) else 0
  let r := if p = b j then T j (a (σ j)) q else 0
  have hupdate_ite (c : Prop) [Decidable c] (x : A) :
      P (update f j (if c then x else 0)) = if c then P (update f j x) else 0 := by
    split_ifs
    · rfl
    · simpa only [P, MultilinearMap.mkPiAlgebraFin_apply] using
        (MultilinearMap.mkPiAlgebraFin ℤ n A).map_update_zero f j
  have hl : P (update f j l) =
      if q = a (σ j) then P (fun k ↦ T k (update a (σ j) p (σ k)) (b k)) else 0 := by
    simp only [l, hupdate_ite]
    congr 2
    funext k
    by_cases hk : k = j <;> simp [f, hk]
  have hr : P (update f j r) =
      if p = b j then P (fun k ↦ T k (a (σ k)) (update b j q k)) else 0 := by
    simp only [r, hupdate_ite]
    congr 2
    funext k
    by_cases hk : k = j <;> simp [f, hk]
  have hbracket : ⁅E p q, T j (a (σ j)) (b j)⁆ = l - r := by
    simpa only [T, l, r] using branchingCapelli_lie_shifted_entry E hE (u - (j.val : K))
  rw [hbracket, ← hl, ← hr]
  simpa only [P, MultilinearMap.mkPiAlgebraFin_apply] using
    (MultilinearMap.mkPiAlgebraFin ℤ n A).map_update_sub f j l r

/-- The commutator of a matrix unit with a quantum minor is the sum of the row-index
replacements minus the sum of the column-index replacements. Repeated indices are allowed,
and the relations are needed only between the acting entry `E p q` and the unshifted entries
of the minor. -/
theorem branchingCapelli_lie_quantumMinor (E : Matrix ι ι A) {p q : ι} (u : K) (a b : Fin n → ι)
    (hE : ∀ i j, ⁅E p q, E (a i) (b j)⁆ = (if q = a i then E p (b j) else 0) -
      (if p = b j then E (a i) q else 0)) :
    ⁅E p q, E.branchingCapelli_quantumMinor u a b⁆ =
      (∑ i, if q = a i then E.branchingCapelli_quantumMinor u (update a i p) b else 0) -
        ∑ j, if p = b j then E.branchingCapelli_quantumMinor u a (update b j q) else 0 := by
  let T (j : Fin n) (i k : ι) :=
    (if i = k then algebraMap K A (u - (j.val : K)) else 0) + E i k
  let P (f : Fin n → A) := (List.ofFn f).prod
  have hminor (c d : Fin n → ι) : E.branchingCapelli_quantumMinor u c d =
      ∑ σ : Perm (Fin n), sign σ • P (fun j ↦ T j (c (σ j)) (d j)) := by
    simp only [branchingCapelli_quantumMinor_eq_columnDet, branchingCapelli_columnDet_apply, of_apply, P, T]
  have hslot (σ : Perm (Fin n)) (j : Fin n) :
      P (update (fun k ↦ T k (a (σ k)) (b k)) j ⁅E p q, T j (a (σ j)) (b j)⁆) =
        (if q = a (σ j) then P (fun k ↦ T k (update a (σ j) p (σ k)) (b k)) else 0) -
          (if p = b j then P (fun k ↦ T k (a (σ k)) (update b j q k)) else 0) :=
    branchingCapelli_lie_quantumMinor_summand E u a b σ j (hE _ _)
  have hprod (f : Fin n → A) : ⁅E p q, P f⁆ = ∑ j, P (update f j ⁅E p q, f j⁆) := by
    apply TauCeti.branchingCapelli_map_prod_ofFn_of_leibniz (fun z ↦ ⁅(E p q : A), z⁆) _ f
    intro x y
    simp only [Ring.lie_def]
    noncomm_ring
  simp only [hminor, Units.smul_def]
  rw [lie_sum (L := A) (M := A)]
  simp_rw [lie_zsmul (L := A) (M := A), hprod, hslot, Finset.sum_sub_distrib, smul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  · simp_rw [Finset.smul_sum, smul_ite, smul_zero]
    conv_lhs =>
      arg 2
      ext σ
      rw [Equiv.sum_comp σ (fun i ↦
        if q = a i then (sign σ).val • P (fun k ↦ T k (update a i p (σ k)) (b k)) else 0)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : q = a i <;> simp [h, P]
  · simp_rw [Finset.smul_sum, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : p = b j <;> simp [h, P]

/-- Diagonal matrix units commute with every principal quantum minor, including the full
quantum determinant. The principal tuple may repeat indices. -/
theorem branchingCapelli_lie_diagonal_quantumMinor_self (E : Matrix ι ι A) {p : ι} (u : K) (a : Fin n → ι)
    (hE : ∀ i j, ⁅E p p, E (a i) (a j)⁆ = (if p = a i then E p (a j) else 0) -
      (if p = a j then E (a i) p else 0)) : ⁅E p p, E.branchingCapelli_quantumMinor u a a⁆ = 0 := by
  rw [E.branchingCapelli_lie_quantumMinor u a a hE, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : p = a i <;> simp [hi]

end

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
Adapted from TauCeti/Algebra/Lie/GeneralLinear/QuantumMinor/Centrality.lean
Tau Ceti revision 4015761eda3b1a2376b3fc5193ff0e3f5e4c707f (Apache-2.0).
Checked as local source under the pinned toolchain. The compatibility copy
uses local names and retains the declarations needed for the application.
-/

namespace Matrix

section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι K A : Type*} [DecidableEq ι] [CommRing K] [Ring A] [Algebra K A] {n m : ℕ}

/-- A principal quantum minor commutes with entries in its block and in the complementary
block. Taking `a = id` gives centrality against each entry for the full quantum determinant. -/
theorem branchingCapelli_commute_quantumMinor_self (E : Matrix ι ι A) (hE : E.branchingCapelli_HasMatrixUnitLieRelations)
    (u : K) (a : Fin n → ι) {p q : ι} (h : p ∈ Set.range a ↔ q ∈ Set.range a) :
    Commute (E p q) (E.branchingCapelli_quantumMinor u a a) := by
  refine commute_iff_lie_eq.mpr ?_
  have hbracket := branchingCapelli_hasMatrixUnitLieRelations_iff.mp hE
  have hr (i j : Fin n) : ⁅E p q, E (a i) (a j)⁆ =
      (if q = a i then E p (a j) else 0) - (if p = a j then E (a i) q else 0) := by
    simpa only [Ring.lie_def, eq_comm (a := p)] using hbracket p q (a i) (a j)
  by_cases hpq : p = q
  · subst q
    exact E.branchingCapelli_lie_diagonal_quantumMinor_self u a hr
  rw [E.branchingCapelli_lie_quantumMinor u a a hr]
  have hcollision {i j : Fin n} {s t : ι} (hi : a i = s) (hj : a j = t) (hst : s ≠ t) :
      ¬ Function.Injective (Function.update a i t) := by
    have hji : j ≠ i := fun e ↦ hst (hi.symm.trans (e ▸ hj))
    intro hinj
    exact hji ((hinj (by simp [hji, hj])).symm)
  have hl : (∑ i, if q = a i then E.branchingCapelli_quantumMinor u (Function.update a i p) a else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hi
    · obtain ⟨j, hj⟩ := h.mpr ⟨i, hi.symm⟩
      exact E.branchingCapelli_quantumMinor_eq_zero_of_not_injective_left u _ _ (hcollision hi.symm hj (Ne.symm hpq))
    · rfl
  have hc : (∑ j, if p = a j then E.branchingCapelli_quantumMinor u a (Function.update a j q) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hj
    · obtain ⟨i, hi⟩ := h.mp ⟨j, hj.symm⟩
      exact E.branchingCapelli_quantumMinor_eq_zero_of_not_injective_right hE u _ _ (hcollision hj.symm hi hpq)
    · rfl
  rw [hl, hc, sub_self]


end

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
Adapted from TauCeti/Algebra/Lie/GeneralLinear/QuantumMinor/HighestWeight.lean
Tau Ceti revision 4015761eda3b1a2376b3fc5193ff0e3f5e4c707f (Apache-2.0).
Checked as local source under the pinned toolchain. The compatibility copy
uses local names and retains the declarations needed for the application.
-/

namespace Matrix

section

/-- The Capelli eigenvalue on a highest weight vector for the ordered principal block `a`.
For the full quantum determinant, take `a = id`. -/
theorem branchingCapelli_quantumMinor_smul_of_highestWeight {ι K A M : Type*} [DecidableEq ι] [CommRing K]
    [Ring A] [Algebra K A] [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    {n : ℕ} (E : Matrix ι ι A) (u : K) {a : Fin n → ι} (ha : Function.Injective a)
    (v : M) (ν : Fin n → K)
    (hupper : ∀ i j, i < j → E (a i) (a j) • v = 0)
    (hdiag : ∀ i, E (a i) (a i) • v = ν i • v) :
    E.branchingCapelli_quantumMinor u a a • v = (∏ j : Fin n, (u - (j.val : K) + ν j)) • v := by
  rw [branchingCapelli_quantumMinor_eq_columnDet]
  apply branchingCapelli_columnDet_smul_of_upper_smul_eq_zero
  · intro i j hij
    simpa only [of_apply, ite_eq_right (ha.ne hij.ne), zero_add] using hupper i j hij
  · intro i
    simp only [of_apply, ↓reduceIte, add_smul, algebraMap_smul, hdiag]

end

end Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

theorem MolevCapelliScalarAction : (∀ (m : Nat) (V : Type*) [AddCommGroup V] [Module Complex V]
    (D : Matrix (Fin m) (Fin m) Complex →ₗ⁅Complex⁆ Module.End Complex V)
    (γ : Fin m → Complex) (top : V),
  let X : Fin m → Fin m → Module.End Complex V := fun i j => D (Matrix.single i j 1)
  top ≠ 0 →
  (∀ i, X i i top = γ i • top) →
  (∀ i j, i < j → X i j top = 0) →
  (∀ W : Submodule Complex V, top ∈ W →
    (∀ i j (v : V), v ∈ W → X i j v ∈ W) → W = ⊤) →
  ∀ (u : Complex) (v : V),
    let C : Module.End Complex V := ∑ σ : Equiv.Perm (Fin m),
      (((Equiv.Perm.sign σ : ℤˣ) : Int) : Complex) •
        (List.ofFn fun j : Fin m =>
          X (σ j) j + if σ j = j then (u - (j.val : Complex)) • 1 else 0).prod
    C v = (∏ j : Fin m, (u + γ j - (j.val : Complex))) • v) :=
(by
  intro m V _ _ D γ top X _htop hdiag hupper hcyclic u v C
  -- Step 1. Match the increasing-column product in Molev (2.21).
  -- This determinant is the input to the raising coefficient (1) in Alphabeta Math's
  -- general-branching-overlap.tex. The index j starts at zero, giving shift u - j.
  let E : Matrix (Fin m) (Fin m) (Module.End Complex V) := Matrix.of X
  let Q := E.branchingCapelli_quantumMinor u id id
  have hC : C = Q := by
    dsimp only [C, Q]
    rw [Matrix.branchingCapelli_quantumMinor_eq_columnDet, Matrix.branchingCapelli_columnDet_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, Int.cast_smul_eq_zsmul Complex]
    congr 1
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    simp only [Matrix.of_apply, E, id_eq, add_comm]
    split_ifs with h
    · rw [Algebra.algebraMap_eq_smul_one]
    · rfl
  -- Step 2. Establish the centrality invoked after Molev (2.21).
  -- The checked Tau Ceti argument uses adjacent column alternation and the
  -- ordered-product commutator formula in place of exterior coefficient extraction.
  -- The Lie hom gives the matrix-unit bracket, and id includes every row and column.
  have hE : E.branchingCapelli_HasMatrixUnitLieRelations := by
    intro a b c d
    have h := D.map_lie (Matrix.single a b 1) (Matrix.single c d 1)
    rw [Matrix.lie_single_single, map_sub] at h
    simpa only [E, X, Matrix.of_apply, Ring.lie_def, one_mul, apply_ite D, map_zero] using h.symm
  have hcomm (a b : Fin m) : Commute (X a b) Q :=
    E.branchingCapelli_commute_quantumMinor_self hE u id
      (iff_of_true ⟨a, rfl⟩ ⟨b, rfl⟩)
  -- Step 3. Evaluate on the highest vector as in Molev (2.22). The rightmost
  -- column acts first. Its strictly upper entries
  -- kill top, so induction on the last-column expansion gives the product.
  let eigenvalue : Complex := ∏ j : Fin m, (u + γ j - (j.val : Complex))
  have htop : Q top = eigenvalue • top := by
    have h := E.branchingCapelli_quantumMinor_smul_of_highestWeight u
      (a := id) Function.injective_id top γ hupper hdiag
    simpa only [Q, eigenvalue, Module.End.smul_def, sub_add_eq_add_sub] using h
  -- Step 4. The eigenspace contains top and is invariant under every matrix unit.
  -- Cyclic generation therefore propagates the eigenvalue to the whole module.
  let W := LinearMap.ker (Q - eigenvalue • (1 : Module.End Complex V))
  have hw (x : V) : x ∈ W ↔ Q x = eigenvalue • x := by
    simp [W, LinearMap.mem_ker, sub_eq_zero]
  have hall : W = ⊤ := hcyclic W ((hw top).mpr htop) (by
    intro i j x hx
    have hc := congrArg (fun f : Module.End Complex V => f x) (hcomm i j).eq.symm
    change Q (X i j x) = X i j (Q x) at hc
    exact (hw _).mpr (by rw [hc, (hw x).mp hx, map_smul]))
  rw [hC]
  exact (hw v).mp (hall ▸ Submodule.mem_top))

#print axioms MolevCapelliScalarAction
