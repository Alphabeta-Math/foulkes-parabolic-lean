import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import Mathlib.Data.Sym.Card
noncomputable section
open scoped Classical
def endpoint : Prop :=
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
  let characteristic : MvPolynomial (Fin 3) Complex :=
    letI : DecidableEq (Fin 3) := Classical.decEq (Fin 3)
    Finset.sum Finset.univ (fun shape : Nat.Partition N =>
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape)) χ •
        TauCeti.schurPoly (Fin 3) Complex shape)
  let monomialWeight (c s : Int) : Complex :=
    let i := (N : Int) - s - c
    if 0 ≤ i ∧ 0 ≤ s ∧ 0 ≤ c then
      AddMonoidAlgebra.coeff characteristic
        (Finsupp.single (0 : Fin 3) i.toNat +
          Finsupp.single (1 : Fin 3) s.toNat + Finsupp.single (2 : Fin 3) c.toNat)
    else 0
  let Triple := { t : Fin 3 → Fin (a + 1) //
    Finset.sum Finset.univ (fun i => (t i).val) = a }
  let coordinateSum (i : Fin 3) (m : Sym Triple b) : Int :=
    Multiset.sum (Multiset.map (fun t : Triple => Int.ofNat (t.val i).val) (Sym.toMultiset m))
  ∀ (c s : Int),
    monomialWeight c s =
      (Fintype.card { m : Sym Triple b // coordinateSum 1 m = s ∧ coordinateSum 2 m = c } :
        Complex)
#check endpoint
#print TauCeti.ClassFunction.characterPairing
#print TauCeti.spechtModuleℂ
#print Sym.toMultiset
