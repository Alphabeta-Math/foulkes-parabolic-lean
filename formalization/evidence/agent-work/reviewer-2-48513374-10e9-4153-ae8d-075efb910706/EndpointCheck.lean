import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import Mathlib.RepresentationTheory.FDRep
import Mathlib.Data.Complex.Basic

noncomputable section

def endpoint : Prop :=
∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
  Nonempty (CategoryTheory.Iso
    (TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex)))
    (FDRep.ofShrink (Representation.ofMulAction Complex G (G ⧸ H))))

#check endpoint
#print endpoint
#check FDRep.ofShrinkEquiv
#check TauCeti.indFDRepForgetEquiv
