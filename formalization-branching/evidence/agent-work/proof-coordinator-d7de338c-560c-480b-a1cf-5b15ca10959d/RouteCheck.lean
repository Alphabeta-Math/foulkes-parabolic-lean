import FoulkesBranching.RisingFactorial
import FoulkesBranching.VandermondeIdentity
import FoulkesBranching.PolynomialFiniteDifferenceIdentity
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
#print axioms RisingFactorial
#print axioms VandermondeIdentity
#print axioms PolynomialFiniteDifferenceIdentity
#check @FoulkesBranchingProbe.alternating_binomial_eval
#check @Fin.lastCases_castSucc
#check @Fin.lastCases_last
#check @Fin.val_add
#check @Fin.val_castSucc
#check @Fin.val_succ
#check @Fin.cases_zero
#check @Fin.cases_succ
#check @List.ofFn_eq_map
#check @List.finRange_succ
#check @List.prod_cons
#check @List.zipWith_cons_cons
#check @Finset.filter_lt_eq_Ioi
#check @Finset.mem_powerset
#check @Finset.sort_empty
#check @Finset.mem_sort
#check @Nat.factorial_succ
#check @LinearMap.IsSymm
#check @Unitary.toUnits
#check @Matrix.mem_unitaryGroup_iff'
#check @Unitary.val_toUnits_apply
