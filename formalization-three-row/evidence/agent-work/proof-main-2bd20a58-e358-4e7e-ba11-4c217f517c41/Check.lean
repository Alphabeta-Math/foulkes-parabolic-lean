import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic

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
  let : Fintype H := Fintype.ofFinite H
  intro W V
  -- The identity elements give positive group orders, so both orders are invertible over ℂ.
  let : Invertible (Nat.card G : Complex) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let : Invertible (Nat.card H : Complex) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  -- Alphabeta Math, step 1.1. The statement uses the character of the actual induced
  -- representation. TauCeti computes Hom(second, first), so swap the arguments before
  -- applying its dimension formula to obtain Hom(Ind W, V).
  rw [TauCeti.ClassFunction.characterPairing_symm
        (TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep W)) _,
      TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank]
  -- Step 1.2. The subgroup pairing uses the character of the actual restriction.
  -- Swap here too so the dimension formula gives Hom(W, Res V).
  rw [TauCeti.ClassFunction.characterPairing_symm (TauCeti.ClassFunction.ofFDRep W) _,
      TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank]
  -- Steps 1.2 and 2.1. A subgroup of a finite group has finite index. The left
  -- adjunction is ℂ-linear, so its finrank equality gives the equality of the casts.
  rw [(FDRep.indResFDRepHomEquiv W V).finrank_eq]

#print axioms ComplexCharacterFrobeniusReciprocity
#print axioms TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank
#print axioms TauCeti.ClassFunction.characterPairing_symm
#print axioms FDRep.indResFDRepHomEquiv
