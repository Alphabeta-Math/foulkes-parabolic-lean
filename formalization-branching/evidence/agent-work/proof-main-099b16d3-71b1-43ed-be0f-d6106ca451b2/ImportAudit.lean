import CapelliEvaluationBase
import QuantumMinorRow
import CapelliRightNormalization
import CapelliLeftNormalization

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
