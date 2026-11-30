import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.CharacterTable.Values

def ReviewedEndpoint : Prop :=
∀ (G : Type*) [Group G] [Fintype G] (H : Subgroup G),
  letI : Fintype H := Fintype.ofFinite H
  ∀ (W : FDRep Complex H) (V : FDRep Complex G),
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep W))
        (TauCeti.ClassFunction.ofFDRep V) =
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep W)
        (TauCeti.ClassFunction.ofFDRep (Subgroup.resFDRep H V))

#check ReviewedEndpoint
#check FDRep.conj_char
#check TauCeti.ClassFunction.characterPairing_apply
#check TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank
#check TauCeti.indFDRepForgetEquiv
#check Subgroup.comap_subtype_ofFDRep
