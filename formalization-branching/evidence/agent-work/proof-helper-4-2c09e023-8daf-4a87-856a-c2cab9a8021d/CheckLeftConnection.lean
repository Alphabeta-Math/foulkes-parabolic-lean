import CapelliLeftNormalization

namespace MolevCapelliEvaluationSupport

attribute [local instance 100] LieRing.ofAssociativeRing

theorem assemble_with_checked_left {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (hright : CapelliRightType (n := n) (V := V))
    (hconvert : ∀ (D : MatrixAction n V) (i : Fin (n + 1)) (u : Complex),
      columnMinor D (leftRow i) (leftColumn i) u = rowMinor D (leftRow i) (leftColumn i) u) :
    MolevCapelliRaiseLowerEvaluationType (n := n) (V := V) :=
  assemble_evaluations hright (left_capelli_normalization hconvert)

end MolevCapelliEvaluationSupport

#print axioms MolevCapelliEvaluationSupport.assemble_with_checked_left
