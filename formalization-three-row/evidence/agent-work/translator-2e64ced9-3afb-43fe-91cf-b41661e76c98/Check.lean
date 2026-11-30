import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

noncomputable def checkedEndpoint : Prop :=
  ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
    let N := a * b
    let G := Equiv.Perm (Fin N)
    let reindex : Fin b × Fin a ≃ Fin N :=
      Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
    let H : Subgroup G :=
      MonoidHom.range (MonoidHom.comp (Equiv.permCongrHom reindex).toMonoidHom
        (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
    let F : FDRep Complex G :=
      TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
    let χ := TauCeti.ClassFunction.ofFDRep F
    ∀ (σ : Type) [Fintype σ],
      letI : DecidableEq σ := Classical.decEq σ
      Finset.sum Finset.univ (fun shape : Nat.Partition N =>
        TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape)) χ •
          TauCeti.schurPoly σ Complex shape) =
        MvPolynomial.eval₂ MvPolynomial.C
          (fun s : Sym σ a =>
            Multiset.prod (Multiset.map (MvPolynomial.X : σ → MvPolynomial σ Complex)
              (Sym.toMultiset s)))
          (MvPolynomial.hsymm (Sym σ a) Complex b)

private theorem agreesWithTauCeti {n : Nat} (σ : Type) [Fintype σ]
    (h : n ≤ Fintype.card σ) (f : TauCeti.ClassFunction Complex (Equiv.Perm (Fin n))) :
    ((TauCeti.frobeniusCharacteristic σ n h f :
        TauCeti.symmetricHomogeneousSubmodule σ Complex n) : MvPolynomial σ Complex) =
      Finset.sum Finset.univ (fun shape : Nat.Partition n =>
        TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape)) f •
          TauCeti.schurPoly σ Complex shape) :=
  TauCeti.frobeniusCharacteristic_apply σ h f

private theorem agreesWithHom {n : Nat} (F : FDRep Complex (Equiv.Perm (Fin n)))
    (shape : Nat.Partition n) :
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape))
        (TauCeti.ClassFunction.ofFDRep F) =
      (Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F) : Complex) := by
  let _ : Invertible (Nat.card (Equiv.Perm (Fin n)) : Complex) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [TauCeti.ClassFunction.characterPairing_symm]
  exact TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank F (TauCeti.spechtModuleℂ shape)

#print axioms checkedEndpoint
#print axioms agreesWithTauCeti
#print axioms agreesWithHom
