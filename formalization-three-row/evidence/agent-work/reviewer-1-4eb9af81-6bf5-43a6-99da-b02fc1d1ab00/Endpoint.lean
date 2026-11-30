import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable def ReviewedEndpoint : Prop :=
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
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
  let P (n c : Nat) : Polynomial Rat := gaussian (c + n) n
  let error (c n : Nat) : Polynomial Rat :=
    (1 - q) * ((qInteger q c - qInteger (q ^ 2) c) * P (n - 2) c)
  let printedThirdWeightTwo (c n : Nat) : Polynomial Rat :=
    qInteger q c * P (n - 2) c + qInteger q (c - 1) * P (n - 1) c +
      q * gaussian c 2 * P (n - 2) c
  let printedIndividual (c n : Nat) : Polynomial Rat :=
    (q - q ^ 2) * printedThirdWeightTwo c n +
      (q ^ 2 - 1) * (qInteger q c * P (n - 1) c) + (1 - q) * P n c
  let printedMultiplicity (c n r : Nat) : Complex :=
    AddMonoidAlgebra.coeff (Polynomial.map (Rat.castHom Complex) (printedIndividual c n)) (r + 1)
  let multiplicity (c n r : Nat) (hbound : 2 * r + 2 ≤ c * n) : Nat :=
    let N := c * n
    let G := Equiv.Perm (Fin N)
    let reindex : Fin n × Fin c ≃ Fin N :=
      Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm n c))
    let H : Subgroup G :=
      MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
        (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin c)) (Fin n) (Fin c)))
    let F : FDRep Complex G :=
      TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
    let first := N - r - 2
    let shape : Nat.Partition N :=
      Nat.Partition.ofSums N (↑[first, r, 2] : Multiset Nat) (by
        simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
        dsimp only [first, N]
        omega)
    Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
  error a b = error b a ∧
    ∀ (r : Nat), 2 ≤ r → ∀ (hbound : 2 * r + 2 ≤ a * b),
      let hswap : 2 * r + 2 ≤ b * a := (Nat.mul_comm a b) ▸ hbound
      printedMultiplicity a b r - printedMultiplicity b a r =
        (multiplicity a b r hbound : Complex) - (multiplicity b a r hswap : Complex)

#print axioms ReviewedEndpoint
#print axioms TauCeti.spechtModuleℂ
#print axioms TauCeti.indFDRep
#print axioms TauCeti.WreathProduct.imprimitiveToPerm
