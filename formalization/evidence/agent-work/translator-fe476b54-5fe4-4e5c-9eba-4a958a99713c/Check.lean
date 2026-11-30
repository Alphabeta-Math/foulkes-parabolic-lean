import Mathlib.Basic.Complex.Basic
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

theorem TrivialInductionCosetPermutation :
    ∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
      Nonempty (CategoryTheory.Iso
        (TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex)))
        (FDRep.ofShrink (Representation.ofMulAction Complex G (G ⧸ H)))) := by
  intro G _ _ H
  let trivial := FDRep.of (Representation.trivial Complex ↥H Complex)
  let perm := Representation.ofMulAction Complex G (G ⧸ H)
  let induced := TauCeti.indFDRep trivial
  have transport : Representation.Equiv (FDRep.ρ induced) (FDRep.ρ (FDRep.ofShrink perm)) := by
    rw [← FDRep.forget₂_ρ induced]
    exact (TauCeti.indFDRepForgetEquiv trivial).trans
      ((TauCeti.indTrivialEquiv Complex H).trans (FDRep.ofShrinkEquiv perm).symm)
  exact ⟨LinearEquiv.toFDRepIso transport.toLinearEquiv
    (fun g x => Representation.IntertwiningMap.isIntertwining induced.ρ
      (FDRep.ofShrink perm).ρ transport.toIntertwiningMap g x)⟩

#print axioms TrivialInductionCosetPermutation
