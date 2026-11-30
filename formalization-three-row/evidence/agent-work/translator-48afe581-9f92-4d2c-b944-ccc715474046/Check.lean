import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.DoubleCoset
import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

noncomputable def MackeyDoubleCosetMultiplicity : Prop :=
  ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  ∀ (color : Fin (a * b) → Fin 3),
    let L := Fin (a * b)
    let G := Equiv.Perm L
    let K : Subgroup G := TauCeti.fiberSubgroup color
    let reindex : Fin b × Fin a ≃ L :=
      Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
    let H : Subgroup G :=
      MonoidHom.range (MonoidHom.comp (Equiv.permCongrHom reindex).toMonoidHom
        (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
    let P : FDRep Complex G :=
      FDRep.of (Representation.ofMulAction Complex G (HasQuotient.Quotient G K))
    let F : FDRep Complex G :=
      TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep P) (TauCeti.ClassFunction.ofFDRep F) =
      (Nat.card (DoubleCoset.Quotient (↑K : Set G) (↑H : Set G)) : Complex)

#print axioms MackeyDoubleCosetMultiplicity
