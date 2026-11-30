import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

def reviewedEndpoint : Prop :=
∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
  Nonempty (CategoryTheory.Iso
    (TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex)))
    (FDRep.ofShrink (Representation.ofMulAction Complex G (G ⧸ H))))

#check reviewedEndpoint
