import CapelliRightNormalization

namespace MolevCapelliEvaluationSupport

#print axioms capelliRight
#print axioms capelliRightChain

example {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (hleft : CapelliLeftType (n := n) (V := V)) :
    MolevCapelliRaiseLowerEvaluationType (n := n) (V := V) :=
  assemble_evaluations capelliRight hleft

end MolevCapelliEvaluationSupport
