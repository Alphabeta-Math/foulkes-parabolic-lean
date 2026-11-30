import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import FoulkesBranching.FiniteDimensionalSlTwoRepresentations
import FoulkesBranching.IrreducibleSuTwoMomentsAndOverlap
import FoulkesBranching.IrreducibleSuTwoMomentPolynomial

open scoped BigOperators InnerProductSpace
open TauCeti

private abbrev SuTwoMomentSL := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

private theorem suTwoMomentShiftedDerivative (k m : ℕ) (hm : k ≤ m)
    (P : Polynomial ℂ) :
    Polynomial.eval (-1) (Polynomial.derivative^[k] (P * (1 + Polynomial.X) ^ m)) =
      if m = k then Polynomial.eval (-1) P * (k.factorial : ℂ) else 0 := by
  classical
  have hshift (j : ℕ) (hj : j ≤ k) :
      Polynomial.eval (-1) (Polynomial.derivative^[j] ((1 + Polynomial.X : Polynomial ℂ) ^ m)) =
        if m = j then (j.factorial : ℂ) else 0 := by
    rw [add_comm, ← Polynomial.C_1, Polynomial.iterate_derivative_X_add_pow]
    by_cases he : m = j
    · subst m
      simp [Nat.descFactorial_self]
    · have hpos : m - j ≠ 0 := by omega
      simp [he, hpos]
  rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single k]
  · simp only [Polynomial.eval_smul, Polynomial.eval_mul, Nat.choose_self, one_smul,
      Nat.sub_self, Function.iterate_zero_apply, hshift k le_rfl]
    split_ifs <;> simp
  · intro j hj hjk
    have hj' := Finset.mem_range.mp hj
    have hne : m ≠ j := by omega
    rw [Polynomial.eval_smul, Polynomial.eval_mul, hshift j (by omega), if_neg hne,
      mul_zero, smul_zero]
  · simp

private theorem suTwoMomentPolynomialDerivative (k r : ℕ) :
    Polynomial.eval (-1) (Polynomial.derivative^[k]
      (∑ ℓ ∈ Finset.range (k + r + 1),
        Polynomial.C (((k + r).choose ℓ : ℂ) * ((r + ℓ).choose ℓ : ℂ)) *
          Polynomial.X ^ ℓ)) =
      (-1 : ℂ) ^ r * ((k + r).factorial : ℂ) / (r.factorial : ℂ) := by
  classical
  -- Lemma 2's shifted polynomial has a zero of order at least k in every
  -- summand at -1. Precisely the summand t = r has order k.
  rw [irreducibleSuTwoMomentPolynomial_eq, Polynomial.iterate_derivative_sum,
    Polynomial.eval_finsetSum, Finset.sum_eq_single r]
  · have hfac : ((k + r).choose r : ℂ) * (r.factorial : ℂ) * (k.factorial : ℂ) =
        ((k + r).factorial : ℂ) := by
      exact_mod_cast (show (k + r).choose r * r.factorial * k.factorial = (k + r).factorial by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r k),
          Nat.add_sub_cancel_right])
    rw [Nat.add_sub_cancel_right, suTwoMomentShiftedDerivative k k le_rfl, if_pos rfl]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Nat.choose_self, Nat.cast_one, mul_one]
    apply (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero r)).2
    rw [← hfac]
    ring
  · intro t ht htr
    have ht' := Finset.mem_range.mp ht
    rw [suTwoMomentShiftedDerivative k (k + r - t) (by omega), if_neg (by omega)]
  · simp

private theorem suTwoMomentRisingEval (r ℓ : ℕ) :
    Polynomial.eval ((r + 1 : ℕ) : ℝ) (RisingFactorial ℝ ℓ) =
      ((r + 1).ascFactorial ℓ : ℝ) := by
  unfold RisingFactorial
  rw [Polynomial.eval_prod]
  rw [Nat.ascFactorial_eq_prod_range]
  push_cast
  congr 1
  ext i
  simp [Nat.add_comm]
#check Polynomial.eval_finsetSum
#check Polynomial.eval_smul
#check Nat.ascFactorial_eq_prod_range
#check LieSubmodule.lie_mem
#check LieSubmodule.le_iff
#check LieSubmodule.toSubmodule_injective
#check LieSubmodule.mapIic
#check OrderIso.isAtom_iff
#check OrderIso.isAtom_apply
#check isAtom_iff
#check WellFoundedLT.induction
#check Module.Basis.sum_repr
#check inner_smul_left
#check inner_smul_right
#check IsCompl.disjoint
#check Disjoint.eq_bot_of_le
#check Submodule.disjoint_def
#check Submodule.mem_orthogonal
#check Submodule.mem_orthogonal'
#check Submodule.mem_sup
#check LieModuleHom.map_lie
#check LieModule.toEnd
#check LieHom.map_lie
#check LieRing.of_associative_ring_bracket
#check Module.compHom_smul_def
#check LinearMap.smul_apply
#check LinearMap.sum_apply
#check Submodule.sum_mem
#check Complex.conj_ofReal
#check RCLike.conj_natCast
#check DirectSum.IsInternal.submodule_iSup_eq_top
#check TauCeti.isIrreducible_iff_isAtom
#check Nat.descFactorial_eq_zero_iff_lt
#check FiniteDimensionalSlTwoRepresentations
#check irreducibleSuTwoMomentsAndOverlapLie
