import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic

set_option maxHeartbeats 2000000

theorem TrivialInductionCosetPermutation : (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
  Nonempty (CategoryTheory.Iso
    (TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex)))
    (FDRep.ofShrink (Representation.ofMulAction Complex G (HasQuotient.Quotient G H))))) :=
(by
  intro G _ _ H
  -- Finite G gives finite index and finitely many left cosets, so both
  -- the finite-dimensional induction and the shrunken permutation model apply.
  let permutation := Representation.ofMulAction Complex G (HasQuotient.Quotient G H)
  let inductionComparison := TauCeti.indFDRepForgetEquiv
    (FDRep.of (Representation.trivial Complex ↥H Complex))
  -- Alphabeta steps 1.1–3.1 descend covariant functions to left cosets and check
  -- bijectivity and left equivariance. Lean uses the coinvariant model of induction.
  -- Its H-action identifies generators along right cosets; the supplier sends the
  -- generator at x with coefficient z to the basis vector at x⁻¹H with coefficient z.
  -- Inversion converts right translation by g⁻¹ into left translation by g.
  let cosetEquiv := TauCeti.indTrivialEquiv Complex H
  -- Step 4.1 packages the isomorphism. Transport across the two carrier comparisons
  -- so the result is an isomorphism of the universe-polymorphic FDRep objects.
  let equiv := (inductionComparison.trans cosetEquiv).trans
    (FDRep.ofShrinkEquiv permutation).symm
  exact ⟨equiv.toLinearEquiv.toFDRepIso
    (fun g x => congr($(equiv.isIntertwining' g) x))⟩)

#print axioms TauCeti.indFDRepForgetEquiv
#print axioms TauCeti.indTrivialEquiv
#print axioms FDRep.ofShrinkEquiv
#print axioms LinearEquiv.toFDRepIso
#print axioms TrivialInductionCosetPermutation
