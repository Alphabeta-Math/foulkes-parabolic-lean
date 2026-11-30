import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.RepeatedThirdWeightCorrection
import FoulkesThreeRow.LowThirdWeightFormulas
import FoulkesThreeRow.SixTermWeylExpansion
import FoulkesThreeRow.UnorderedIntersectionTripleWeights

noncomputable def endpoint : Prop :=
let a : Nat := 4
let b : Nat := 4
let r : Nat := 3
let N := a * b
let shape : Nat.Partition N :=
  Nat.Partition.ofSums N (↑([11, 3, 2] : List Nat) : Multiset Nat) (by decide)
let G := Equiv.Perm (Fin N)
let reindex : Fin b × Fin a ≃ Fin N :=
  Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
let H : Subgroup G :=
  MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
    (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
let F : FDRep Complex G :=
  TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
let multiplicity : Nat := Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
let χ := TauCeti.ClassFunction.ofFDRep F
let characteristic : MvPolynomial (Fin 3) Complex :=
  letI : DecidableEq (Fin 3) := Classical.decEq (Fin 3)
  Finset.sum Finset.univ (fun μ : Nat.Partition N =>
    TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ μ)) χ •
      TauCeti.schurPoly (Fin 3) Complex μ)
let M (c s : Int) : Complex :=
  let i := (N : Int) - s - c
  if 0 ≤ i ∧ 0 ≤ s ∧ 0 ≤ c then
    AddMonoidAlgebra.coeff characteristic
      (Finsupp.single (0 : Fin 3) (Int.toNat i) +
        Finsupp.single (1 : Fin 3) (Int.toNat s) + Finsupp.single (2 : Fin 3) (Int.toNat c))
  else 0
let Triple := { t : Fin 3 → Fin (a + 1) //
  Finset.sum Finset.univ (fun i => Fin.val (t i)) = a }
let coordinateSum (i : Fin 3) (m : Sym Triple b) : Int :=
  Multiset.sum (Multiset.map (fun t : Triple => Int.ofNat (Fin.val (t.val i))) (Sym.toMultiset m))
let multisetCount (c s : Int) : Nat :=
  Fintype.card { m : Sym Triple b // coordinateSum 1 m = s ∧ coordinateSum 2 m = c }
let termIndices : List (Int × Int) := [(2, 3), (1, 4), (2, 2), (0, 4), (1, 2), (0, 3)]
let counts := List.map (fun p => multisetCount p.1 p.2) termIndices
let weylTerms := List.map (fun p => M p.1 p.2) termIndices
let q : Polynomial Rat := Polynomial.X
let qInteger (s : Nat) : Polynomial Rat :=
  Finset.sum (Finset.range s) (fun j => q ^ j)
let gaussianInt : Nat → Nat → Polynomial Int :=
  Nat.rec (motive := fun _ => Nat → Polynomial Int)
    (fun
      | 0 => 1
      | _ + 1 => 0)
    (fun _ previous => fun
      | 0 => 1
      | k + 1 => previous k + (Polynomial.X : Polynomial Int) ^ (k + 1) * previous (k + 1))
let gaussian (u v : Nat) : Polynomial Rat :=
  Polynomial.map (Int.castRingHom Rat) (gaussianInt u v)
let P (n : Nat) : Polynomial Rat := gaussian (a + n) n
let printedIndividual : Polynomial Rat :=
  gaussian (a + b - 2) a * (q * (1 + q ^ 2) * (1 - q ^ 2 + q - q ^ a)) +
    gaussian (a + b - 1) a * (q ^ (a + 1) - 1) + (1 - q) * gaussian (a + b) a
let correctedThirdWeightTwo : Polynomial Rat :=
  qInteger (a - 1) * P (b - 1) + gaussian (a + 1) 2 * P (b - 2)
let correctedIndividual : Polynomial Rat :=
  (q - q ^ 2) * correctedThirdWeightTwo +
    (q ^ 2 - 1) * (qInteger a * P (b - 1)) + (1 - q) * P b
weylTerms = List.map (fun n : Nat => (n : Complex)) counts ∧
  counts = [14, 10, 9, 5, 4, 3] ∧
  (multiplicity : Complex) = M 2 3 - M 1 4 - M 2 2 + M 0 4 + M 1 2 - M 0 3 ∧
  multiplicity = 1 ∧
  AddMonoidAlgebra.coeff printedIndividual (r + 1) = 3 ∧
  AddMonoidAlgebra.coeff correctedIndividual (r + 1) = (multiplicity : Rat)

set_option pp.all true in
#print endpoint
set_option pp.all true in
#check UnorderedIntersectionTripleWeights
set_option pp.all true in
#check LowThirdWeightFormulas
set_option pp.all true in
#check SixTermWeylExpansion
