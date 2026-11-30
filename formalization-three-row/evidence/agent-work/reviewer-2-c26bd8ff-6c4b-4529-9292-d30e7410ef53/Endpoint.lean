import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

def endpoint : Prop :=
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let N := a * b
  let G := Equiv.Perm (Fin N)
  let reindex : Fin b × Fin a ≃ Fin N :=
    Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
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
  let monomialWeight (c s : Int) : Complex :=
    let i := (N : Int) - s - c
    if 0 ≤ i ∧ 0 ≤ s ∧ 0 ≤ c then
      AddMonoidAlgebra.coeff (characteristic (Fin 3))
        (Finsupp.single (0 : Fin 3) (Int.toNat i) +
          Finsupp.single (1 : Fin 3) (Int.toNat s) + Finsupp.single (2 : Fin 3) (Int.toNat c))
    else 0
  let thirdWeight (c : Int) : Polynomial Complex :=
    Finset.sum (Finset.range (N + 1)) (fun s =>
      Polynomial.monomial s (monomialWeight c (s : Int)))
  let q : Polynomial Rat := Polynomial.X
  let qInteger (x : Polynomial Rat) (s : Nat) : Polynomial Rat :=
    Finset.sum (Finset.range s) (fun j => x ^ j)
  let gaussianInt : Nat → Nat → Polynomial Int :=
    Nat.rec (motive := fun _ => Nat → Polynomial Int)
      (fun
        | 0 => 1
        | _ + 1 => 0)
      (fun _ previous => fun
        | 0 => 1
        | k + 1 => previous k + (Polynomial.X : Polynomial Int) ^ (k + 1) * previous (k + 1))
  let gaussian : Nat → Nat → Polynomial Rat :=
    fun u v => Polynomial.map (Int.castRingHom Rat) (gaussianInt u v)
  let P : Nat → Nat → Polynomial Rat := fun n c => gaussian (c + n) n
  let toComplex := Polynomial.map (Rat.castHom Complex)
  let repeated : Polynomial Rat :=
    Finset.sum (Finset.range a) (fun j => q ^ (j + j))
  let printedThirdWeightTwo : Polynomial Rat :=
    qInteger q a * P (b - 2) a + qInteger q (a - 1) * P (b - 1) a +
      q * gaussian a 2 * P (b - 2) a
  let printedIndividual : Polynomial Rat :=
    (q - q ^ 2) * printedThirdWeightTwo +
      (q ^ 2 - 1) * (qInteger q a * P (b - 1) a) + (1 - q) * P b a
  let printedMinusCorrect : Polynomial Rat :=
    (qInteger q a - qInteger (q ^ 2) a) * P (b - 2) a
  repeated = qInteger (q ^ 2) a ∧
    toComplex printedThirdWeightTwo - thirdWeight 2 = toComplex printedMinusCorrect ∧
    ∀ (r : Nat) (hr : 2 ≤ r) (hbound : 2 * r + 2 ≤ a * b),
      let first := N - r - 2
      let shape : Nat.Partition N :=
        Nat.Partition.ofSums N (↑[first, r, 2] : Multiset Nat) (by
          simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
          dsimp only [first, N]
          omega)
      let multiplicity : Nat :=
        Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
      (AddMonoidAlgebra.coeff (toComplex printedIndividual) (r + 1)) -
          (multiplicity : Complex) =
        AddMonoidAlgebra.coeff (toComplex ((1 - q) * printedMinusCorrect)) r

#check endpoint
#print axioms endpoint
#check TauCeti.sum_characterPairing_smul_schurPoly
#check TauCeti.ClassFunction.characterPairing_symm
#check TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank
