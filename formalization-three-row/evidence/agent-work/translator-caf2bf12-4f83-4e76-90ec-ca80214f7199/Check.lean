import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.RepresentationTheory.CharacterTable.Values
import Mathlib.Basic.Complex.Basic

theorem ComplexCharacterFrobeniusReciprocity :
    ∀ (G : Type*) [Group G] [Fintype G] (H : Subgroup G),
      letI : Fintype H := Fintype.ofFinite H
      ∀ (W : FDRep Complex H) (V : FDRep Complex G),
        TauCeti.ClassFunction.characterPairing
            (TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep W))
            (TauCeti.ClassFunction.ofFDRep V) =
          TauCeti.ClassFunction.characterPairing
            (TauCeti.ClassFunction.ofFDRep W)
            (TauCeti.ClassFunction.ofFDRep (Subgroup.resFDRep H V)) := by
  intro G _ _ H
  letI : Fintype H := Fintype.ofFinite H
  intro W V
  letI : Invertible (Nat.card G : Complex) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  letI : Invertible (Nat.card H : Complex) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [TauCeti.ClassFunction.characterPairing_symm
        (TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep W)) _,
      TauCeti.ClassFunction.characterPairing_symm
        (TauCeti.ClassFunction.ofFDRep W) _,
      TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank,
      TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank,
      (FDRep.indResFDRepHomEquiv W V).finrank_eq]

#print axioms ComplexCharacterFrobeniusReciprocity

private theorem pairing_eq_hermitian
    {K : Type*} [Group K] [Fintype K] (A B : FDRep Complex K) :
    TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofFDRep A) (TauCeti.ClassFunction.ofFDRep B) =
    (Nat.card K : Complex)⁻¹ *
      Finset.sum Finset.univ
        (fun g : K => FDRep.character A g * (starRingEnd Complex) (FDRep.character B g)) := by
  simp only [TauCeti.ClassFunction.characterPairing_apply,
    TauCeti.ClassFunction.ofFDRep_apply, FDRep.conj_char]

private theorem restriction_character
    {G : Type*} [Group G] (H : Subgroup G) (V : FDRep Complex G) (h : H) :
    FDRep.character (Subgroup.resFDRep H V) h = FDRep.character V (Subgroup.subtype H h) := rfl

#print axioms pairing_eq_hermitian
#print axioms restriction_character
