import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.Polynomial.Basic

def FoulkesFrobeniusCharacteristic : Prop :=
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

def ThirdWeightPolynomials : Prop :=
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
  let characteristic (σ : Type) [Fintype σ] : MvPolynomial σ Complex :=
    letI : DecidableEq σ := Classical.decEq σ
    Finset.sum Finset.univ (fun shape : Nat.Partition N =>
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape)) χ •
        TauCeti.schurPoly σ Complex shape)
  let plethysm (σ : Type) [Fintype σ] : MvPolynomial σ Complex :=
    letI : DecidableEq σ := Classical.decEq σ
    MvPolynomial.eval₂ MvPolynomial.C
      (fun t : Sym σ a =>
        Multiset.prod (Multiset.map (MvPolynomial.X : σ → MvPolynomial σ Complex)
          (Sym.toMultiset t)))
      (MvPolynomial.hsymm (Sym σ a) Complex b)
  let monomialWeight (c s : Int) : Complex :=
    let i := (N : Int) - s - c
    if 0 ≤ i ∧ 0 ≤ s ∧ 0 ≤ c then
      AddMonoidAlgebra.coeff (characteristic (Fin 3))
        (Finsupp.single (0 : Fin 3) i.toNat +
          Finsupp.single (1 : Fin 3) s.toNat + Finsupp.single (2 : Fin 3) c.toNat)
    else 0
  let thirdWeight (c : Int) : Polynomial Complex :=
    Finset.sum (Finset.range (N + 1)) (fun s =>
      Polynomial.monomial s (monomialWeight c (s : Int)))
  (∀ (σ : Type) [Fintype σ], characteristic σ = plethysm σ) ∧
    ∀ (c s : Int),
      (if 0 ≤ s then AddMonoidAlgebra.coeff (thirdWeight c) s.toNat else 0) = monomialWeight c s

example (h : ThirdWeightPolynomials) : FoulkesFrobeniusCharacteristic :=
  fun a b ha hb => (h a b ha hb).1

#print axioms ThirdWeightPolynomials
