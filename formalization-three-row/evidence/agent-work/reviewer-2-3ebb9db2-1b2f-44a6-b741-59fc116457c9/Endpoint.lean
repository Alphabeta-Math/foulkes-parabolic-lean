import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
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
  let exponents (i j k : Nat) : Fin 3 →₀ Nat :=
    Finsupp.single (0 : Fin 3) i + Finsupp.single (1 : Fin 3) j + Finsupp.single (2 : Fin 3) k
  let weight (i j k : Int) : Complex :=
    if 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k then
      AddMonoidAlgebra.coeff characteristic (exponents (Int.toNat i) (Int.toNat j) (Int.toNat k))
    else 0
  let M (c s : Int) : Complex := weight ((N : Int) - s - c) s c
  let alternantCoeff : Complex :=
    AddMonoidAlgebra.coeff
      (characteristic * TauCeti.alternant (Fin 3) Complex (fun i => 2 - Fin.val i))
      (exponents (first + 2) (r + 1) 2)
  let shift (σ : Equiv.Perm (Fin 3)) (i : Fin 3) : Int :=
    (Fin.val (σ i) : Int) - (Fin.val i : Int)
  let signedWeights : Complex :=
    Finset.sum Finset.univ (fun σ : Equiv.Perm (Fin 3) =>
      ((Equiv.Perm.sign σ : Int) : Complex) *
        weight ((first : Int) + shift σ 0) ((r : Int) + shift σ 1) (2 + shift σ 2))
  (m : Complex) = alternantCoeff ∧
    alternantCoeff = signedWeights ∧
    (m : Complex) =
      M 2 (r : Int) - M 2 ((r : Int) - 1) - M 1 ((r : Int) + 1) +
        M 1 ((r : Int) - 1) + M 0 ((r : Int) + 1) - M 0 (r : Int)

#check ReviewedEndpoint
#print axioms ReviewedEndpoint
#check TauCeti.ClassFunction.characterPairing_symm
#check TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank
