import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import Mathlib.Combinatorics.Enumerative.Partition.Basic

#print axioms Complex
#print axioms Complex.commRing
#print axioms Complex.instAdd
#print axioms Complex.instMul
#print axioms Complex.instRatCast
#print axioms Complex.instField
#print axioms Nat.Partition.instFintype
#print axioms Equiv.Perm.instFintype
#print axioms Equiv.Perm.cycleType
#print axioms Equiv.Perm.partition
#print axioms TauCeti.zPart
#print axioms TauCeti.zPart_pos
#print axioms TauCeti.ClassFunction
#print axioms TauCeti.ClassFunction.toConjClasses
#print axioms TauCeti.partitionEquivConjClasses
#print axioms MvPolynomial
#print axioms MvPolynomial.psumPart
#print axioms TauCeti.symmetricHomogeneousSubmodule
#print axioms TauCeti.frobeniusCharacteristic
#print axioms TauCeti.frobeniusCharacteristic_eq_sum_psumPart

noncomputable def inspectRing : CommSemiring Complex := inferInstance
noncomputable def inspectAdd (a b : Complex) : Complex := a + b
noncomputable def inspectMul (a b : Complex) : Complex := a * b
noncomputable def inspectRat (z : Nat) : Complex := (((z : Rat)⁻¹) : Rat)
noncomputable def inspectDiv (z : Nat) : Complex := (z : Complex)⁻¹
noncomputable def inspectPolynomial (n : Nat) (ρ : Nat.Partition n) : MvPolynomial (Fin n) Complex :=
  MvPolynomial.psumPart (Fin n) Complex ρ
#print axioms inspectRing
#print axioms inspectAdd
#print axioms inspectMul
#print axioms inspectRat
#print axioms inspectDiv
#print axioms inspectPolynomial
