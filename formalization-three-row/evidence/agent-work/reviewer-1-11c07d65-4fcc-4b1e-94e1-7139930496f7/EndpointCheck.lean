import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic

noncomputable def translatedEndpoint : Prop :=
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

#check TauCeti.frobeniusCharacteristic_apply
#check TauCeti.ClassFunction.characterPairing_symm
#check TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank
#check TauCeti.WreathProduct.mem_range_imprimitiveToPerm_iff
#print axioms TauCeti.frobeniusCharacteristic_apply
#print axioms TauCeti.ClassFunction.characterPairing_symm
#print axioms TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank
#print axioms TauCeti.spechtModuleℂ
#print axioms TauCeti.indFDRep
