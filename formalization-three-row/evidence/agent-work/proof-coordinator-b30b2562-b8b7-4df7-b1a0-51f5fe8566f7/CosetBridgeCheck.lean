import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.RepresentationTheory.Character
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

#check TauCeti.indFDRepForgetEquiv
#check TauCeti.indTrivialEquiv
#check Representation.char_iso
#check FDRep.character_ρ
#check TauCeti.char_ofMulAction
#check fun (n : Nat) (H : Subgroup (Equiv.Perm (Fin n))) =>
  Representation.char_iso
    ((TauCeti.indFDRepForgetEquiv (FDRep.of (Representation.trivial Complex ↥H Complex))).trans
      (TauCeti.indTrivialEquiv Complex H))
