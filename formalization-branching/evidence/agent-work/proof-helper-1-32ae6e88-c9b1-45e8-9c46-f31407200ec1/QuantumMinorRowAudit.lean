import QuantumMinorRow

namespace MolevCapelliEvaluationSupport

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]

example (D : MatrixAction n V) (i : Fin (n + 1)) (u : Complex) :
    leftMinor D i u = rowMinor D (leftRow i) (leftColumn i) u := by
  exact columnMinor_eq_rowMinor D (leftRow i) (leftColumn i) u

#check columnMinor_eq_rowMinor
#check Matrix.lie_single_single
#check LieHom.map_lie
#check Equiv.Perm.mclosure_swap_castSucc_succ
#check Submonoid.closure_induction
#check Equiv.sum_comp
#check Equiv.mulRight
#check Fintype.card_perm
#check Fin.revPerm

#print axioms columnMinor_eq_rowMinor

end MolevCapelliEvaluationSupport
