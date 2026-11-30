import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable def ReviewedEndpoint : Prop :=
∀ (a b r : Nat) (_ha : 4 ≤ a) (_hb : 4 ≤ b) (hr : 2 ≤ r)
    (hbound : 2 * r + 2 ≤ a * b),
  let N := a * b
  let first := N - r - 2
  let shape : Nat.Partition N :=
    Nat.Partition.ofSums N (↑[first, r, 2] : Multiset Nat) (by
      simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
      dsimp only [first, N]
      omega)
  let G := Equiv.Perm (Fin N)
  let reindex : Fin b × Fin a ≃ Fin N :=
    Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
  let F : FDRep Complex G :=
    TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
  let m : Nat := Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
  let χ := TauCeti.ClassFunction.ofFDRep F
  let characteristic : MvPolynomial (Fin 3) Complex :=
    Finset.sum Finset.univ (fun μ : Nat.Partition N =>
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ μ)) χ •
        TauCeti.schurPoly (Fin 3) Complex μ)
  let weight (i j k : Int) : Complex :=
    if 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k then
      AddMonoidAlgebra.coeff characteristic
        (Finsupp.single (0 : Fin 3) (Int.toNat i) +
          Finsupp.single (1 : Fin 3) (Int.toNat j) +
          Finsupp.single (2 : Fin 3) (Int.toNat k))
    else 0
  let M (c : Int) : Polynomial Complex :=
    Finset.sum (Finset.range (N + 1)) (fun s =>
      Polynomial.monomial s (weight ((N : Int) - (s : Int) - c) (s : Int) c))
  let q : Polynomial Complex := Polynomial.X
  (m : Complex) = AddMonoidAlgebra.coeff ((1 - q) * (q * M 2 - (q + 1) * M 1 + M 0)) (r + 1)

#print axioms ReviewedEndpoint

-- Definition connection only: the pairing convention and the required Hom direction.
theorem pairing_matches_owner {n : Nat}
    (V W : FDRep Complex (Equiv.Perm (Fin n))) :
    TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofFDRep V) (TauCeti.ClassFunction.ofFDRep W) =
        (Module.finrank Complex (Quiver.Hom V W) : Complex) := by
  letI : Invertible (Nat.card (Equiv.Perm (Fin n)) : Complex) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [TauCeti.ClassFunction.characterPairing_symm]
  exact TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank W V

#print axioms pairing_matches_owner
#print axioms TauCeti.sum_characterPairing_smul_schurPoly
#print axioms TauCeti.spechtModuleℂ
#print axioms TauCeti.indFDRep
#print axioms TauCeti.WreathProduct.imprimitiveToPerm
