import Mathlib.Basic.Complex.Basic
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

theorem TrivialInductionCosetPermutation :
    ∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
      Nonempty (CategoryTheory.Iso
        (TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex)))
        (FDRep.ofShrink (Representation.ofMulAction Complex G
          (HasQuotient.Quotient G H)))) := by
  intro G _ _ H
  let A := FDRep.of (Representation.trivial Complex ↥H Complex)
  let ρ := Representation.ofMulAction Complex G (G ⧸ H)
  let toInd := TauCeti.indFDRepForgetEquiv (S := H) A
  let toCosets := TauCeti.indTrivialEquiv Complex H
  let fromSmall := FDRep.ofShrinkEquiv ρ
  let e : Representation.Equiv (TauCeti.indFDRep (S := H) A).ρ (FDRep.ofShrink ρ).ρ :=
    (toInd.trans toCosets).trans fromSmall.symm
  exact ⟨e.toLinearEquiv.toFDRepIso (fun g x => LinearMap.congr_fun (e.isIntertwining' g) x)⟩

#print axioms TrivialInductionCosetPermutation
