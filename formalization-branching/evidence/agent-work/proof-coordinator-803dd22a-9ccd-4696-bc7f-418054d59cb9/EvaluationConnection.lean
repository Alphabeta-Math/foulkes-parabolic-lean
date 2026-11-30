import QuantumMinorRow
import CapelliRightNormalization
import CapelliLeftNormalization

open MolevCapelliEvaluationSupport

#check @columnMinor_eq_rowMinor
#check @capelliRight
#check @left_capelli_normalization
#check @assemble_evaluations
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
#check (assemble_evaluations capelliRight
  (left_capelli_normalization (fun D i u => columnMinor_eq_rowMinor D (leftRow i) (leftColumn i) u)) :
  MolevCapelliRaiseLowerEvaluationType (n := n) (V := V))
#print axioms columnMinor_eq_rowMinor
#print axioms capelliRight
#print axioms left_capelli_normalization
#print axioms assemble_evaluations
