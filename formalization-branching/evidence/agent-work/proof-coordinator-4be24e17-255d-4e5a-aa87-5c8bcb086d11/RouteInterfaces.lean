import FoulkesBranching.MolevNormalizedLowererHighestness
import FoulkesBranching.MolevCapelliRaiseLowerEvaluation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Ring.Finset

#check @MolevNormalizedLowererHighestness
#check @MolevCapelliRaiseLowerEvaluation
#check @TauCeti.IsRationalRep.isIrreducible_differential
#check @Matrix.submatrix_single_equiv
#check @Matrix.reindexLieEquiv_apply
#check @Matrix.reindex_apply
#check @finRotate_of_lt
#check @finRotate_last
#check @Finset.prod_neg
#check @TauCeti.IsRationalRep.mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential
#check @Matrix.matrix_eq_sum_single
#check @IsSimpleOrder.eq_bot_or_eq_top

section
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
variable (D : MolevLowererDetail.MatrixAction n V) (v : V) (μ : Fin (n + 1) → Int)
variable (i a b : Fin (n + 1))
variable (hμ : Antitone μ) (h : MolevCapelliEvaluationSupport.LeviHighest D μ v) (hab : a < b)

#check (Eq.refl (MolevLowererDetail.lowerer D i) :
  MolevLowererDetail.lowerer D i = MolevCapelliEvaluationSupport.lowerer D i)
#check (Iff.rfl : MolevLowererDetail.LeviHighest D μ v ↔
  MolevCapelliEvaluationSupport.LeviHighest D μ v)
#check (MolevNormalizedLowererHighestness D μ v h i a b hab :
  MolevCapelliEvaluationSupport.root D a.castSucc b.castSucc
    (MolevCapelliEvaluationSupport.lowerer D i v) = 0)
#check (MolevCapelliRaiseLowerEvaluation D μ v hμ h i :
  MolevCapelliEvaluationSupport.capelli D (1 - ((μ i : Complex) - (i.val : Complex))) v =
    (-1 : Complex) ^ (n + 1) •
      MolevCapelliEvaluationSupport.raiser D i (MolevLowererDetail.lowerer D i v))
end

#print axioms MolevNormalizedLowererHighestness
#print axioms MolevCapelliRaiseLowerEvaluation
