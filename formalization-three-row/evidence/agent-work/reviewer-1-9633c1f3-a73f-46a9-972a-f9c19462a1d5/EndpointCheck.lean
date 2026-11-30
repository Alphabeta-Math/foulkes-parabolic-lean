import Mathlib.Analysis.Complex.Basic
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.RepresentationTheory.Induction.Permutation

set_option autoImplicit false

def ReviewedEndpoint : Prop :=
∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
  Nonempty (CategoryTheory.Iso
    (TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex)))
    (FDRep.ofShrink (Representation.ofMulAction Complex G (HasQuotient.Quotient G H))))

#check ReviewedEndpoint
#check TauCeti.indFDRepForgetEquiv
#check FDRep.ofShrinkEquiv
#check Representation.ofMulAction_single
#check MulAction.Quotient.smul_mk
#check FDRep.isoToLinearEquiv
