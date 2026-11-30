import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.ClassSize

def nativeSource (n : Nat) : Type := TauCeti.ClassFunction Complex (Equiv.Perm (Fin n))

def nativeAlphabetTarget (n : Nat) : Type :=
  TauCeti.symmetricHomogeneousSubmodule (Fin n) Complex n

#print axioms Complex
#print axioms Real
#print axioms nativeSource
#print axioms nativeAlphabetTarget
#print axioms Complex.commRing
#print axioms Complex.instRatCast
#print axioms Complex.instField
#print axioms TauCeti.ClassFunction.toConjClasses
#print axioms TauCeti.partitionEquivConjClasses
#print axioms TauCeti.zPart
#print axioms TauCeti.frobeniusCharacteristic
#print axioms TauCeti.frobeniusCharacteristic_eq_sum_psumPart
#print axioms TauCeti.sum_characterPairing_smul_schurPoly

#check TauCeti.ClassFunction
#check TauCeti.symmetricHomogeneousSubmodule
#check TauCeti.sum_characterPairing_smul_schurPoly

def nativeDegreewiseSignature : Type :=
  ∀ n : Nat, LinearMap (RingHom.id Complex)
    (TauCeti.ClassFunction Complex (Equiv.Perm (Fin n))) (Nat.Partition n → Complex)

#print axioms nativeDegreewiseSignature
