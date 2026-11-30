import TauCeti.RepresentationTheory.Induction.Restriction
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.CharacterTable.Values

def reviewedEndpoint : Prop :=
∀ (G : Type*) [Group G] [Fintype G] (H : Subgroup G),
  letI : Fintype H := Fintype.ofFinite H
  ∀ (W : FDRep Complex H) (V : FDRep Complex G),
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep W))
        (TauCeti.ClassFunction.ofFDRep V) =
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep W)
        (TauCeti.ClassFunction.ofFDRep (Subgroup.resFDRep H V))

#check reviewedEndpoint
#check FDRep.conj_char
#check TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank
#check TauCeti.indFDRepForgetEquiv
