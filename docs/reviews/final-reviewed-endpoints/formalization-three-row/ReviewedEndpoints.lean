import FoulkesThreeRow.FoulkesPermutationModule
import FoulkesThreeRow.GaussianRectangleEnumeration
import FoulkesThreeRow.GaussianProductMultiplicity
import FoulkesThreeRow.FoulkesFrobeniusCharacteristic
import FoulkesThreeRow.ThirdWeightPolynomials
import FoulkesThreeRow.MackeyDoubleCosetMultiplicity
import FoulkesThreeRow.ParabolicIntersectionMatrices
import FoulkesThreeRow.UnorderedIntersectionTripleWeights
import FoulkesThreeRow.LowThirdWeightFormulas
import FoulkesThreeRow.UnorderedCoordinatePairGeneratingFunction
import FoulkesThreeRow.WeylAlternation
import FoulkesThreeRow.SixTermWeylExpansion
import FoulkesThreeRow.ThreeVariableSchurSpecialization
import FoulkesThreeRow.GaussianSimplification
import FoulkesThreeRow.GaussianRationalIdentities
import FoulkesThreeRow.KohTreeType
import FoulkesThreeRow.KohTreeExpansion
import FoulkesThreeRow.MarkedKohTreePairs
import FoulkesThreeRow.PositiveCountingRule
import FoulkesThreeRow.QIntegerProductMarkingIdentity
import FoulkesThreeRow.BlockSizeFourPairCount
import FoulkesThreeRow.TwoRowRectangleChainDecomposition
import FoulkesThreeRow.QIntegerProductDecomposition
import FoulkesThreeRow.RepeatedThirdWeightCorrection
import FoulkesThreeRow.RepeatedWeightCounterexample
import FoulkesThreeRow.SwapDifferenceCancellation
import FoulkesThreeRow.ComplexSpechtModule
import FoulkesThreeRow.TrivialInductionCosetPermutation
import FoulkesThreeRow.ComplexCharacterFrobeniusReciprocity

set_option maxHeartbeats 2000000

theorem FinalReviewed_FoulkesPermutationModule : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let N := a * b
  let L := Fin N
  let G := Equiv.Perm L
  let reindex : Fin b × Fin a ≃ L :=
    Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (Equiv.permCongrHom reindex).toMonoidHom
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
  let F : FDRep Complex G :=
    TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
  let IsBlockPartition : Finset (Finset L) → Prop := fun P =>
    P.card = b ∧
      (∀ B ∈ P, Finset.card B = a) ∧
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
      (∀ x : L, ∃ B ∈ P, x ∈ B)
  let X := Subtype IsBlockPartition
  let relabel : G → Finset (Finset L) → Finset (Finset L) := fun σ P =>
    Finset.map (Equiv.finsetCongr σ).toEmbedding P
  let relabel_closed (σ : G) (P : X) : IsBlockPartition (relabel σ P.val) := by
    obtain ⟨hcount, hsize, hdisjoint, hcover⟩ := P.property
    refine ⟨(Finset.card_map _).trans hcount, ?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
      exact (Finset.card_map _).trans (hsize B₀ hB₀)
    · intro B hB C hC hne
      obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
      obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_map.mp hC
      exact (Finset.disjoint_map σ.toEmbedding).2
        (hdisjoint B₀ hB₀ C₀ hC₀ (fun h => hne (congrArg (Equiv.finsetCongr σ) h)))
    · intro x
      obtain ⟨B, hB, hx⟩ := hcover (σ.symm x)
      exact ⟨Equiv.finsetCongr σ B, Finset.mem_map_of_mem _ hB, Finset.mem_map_equiv.mpr hx⟩
  letI : MulAction G X :=
    { smul := fun σ P => ⟨relabel σ P.val, relabel_closed σ P⟩
      one_smul := fun P => by
        apply Subtype.ext
        change relabel (Equiv.refl L) P.val = P.val
        simp [relabel]
      mul_smul := fun σ τ P => by
        apply Subtype.ext
        change relabel (Equiv.trans τ σ) P.val = relabel σ (relabel τ P.val)
        simp only [relabel, Finset.map_map]
        exact congrArg (fun e : Finset L ≃ Finset L => Finset.map e.toEmbedding P.val)
          (Equiv.finsetCongr_trans τ σ).symm }
  letI : Finite X := Finite.of_injective Subtype.val Subtype.val_injective
  let P : FDRep Complex G := FDRep.of (Representation.ofMulAction Complex G X)
  let m : Nat.Partition N → Nat := fun shape =>
    Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
  Nonempty (CategoryTheory.Iso P F) ∧
    ∀ shape : Nat.Partition N, m shape = Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) P)
) := by
  exact _root_.FoulkesPermutationModule
#print axioms FinalReviewed_FoulkesPermutationModule

theorem FinalReviewed_GaussianRectangleEnumeration : (
let _qInteger : Nat → Polynomial Rat :=
  fun s => Finset.sum (Finset.range s) (fun i => (Polynomial.X : Polynomial Rat) ^ i)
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
let P : Nat → Nat → Polynomial Rat :=
  fun b a => gaussian (a + b) b
let embed := algebraMap (Polynomial Rat) (FractionRing (Polynomial Rat))
let q := embed Polynomial.X
(∀ u v : Nat, v ≤ u →
  embed (gaussian u v) =
    Finset.prod (Finset.Icc 1 v) (fun i => (1 - q ^ (u - v + i)) / (1 - q ^ i))) ∧
(∀ b a n : Nat,
  AddMonoidAlgebra.coeff (P b a) n =
    (Finset.card
      (Finset.filter (fun p : Nat.Partition n => Multiset.card (Nat.Partition.parts p) ≤ b)
        (Nat.Partition.restricted n (fun i => i ≤ a))) : Rat))
) := by
  exact _root_.GaussianRectangleEnumeration
#print axioms FinalReviewed_GaussianRectangleEnumeration

theorem FinalReviewed_GaussianProductMultiplicity : (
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
  let toComplex := Polynomial.map (Rat.castHom Complex)
  let q : Polynomial Complex := Polynomial.X
  (m : Complex) =
    AddMonoidAlgebra.coeff
      ((1 - q) * toComplex (gaussian (b - 1) 2) * toComplex (gaussian (a + b - 2) b))
      (r - 2)
) := by
  exact _root_.GaussianProductMultiplicity
#print axioms FinalReviewed_GaussianProductMultiplicity

theorem FinalReviewed_FoulkesFrobeniusCharacteristic : (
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
) := by
  exact _root_.FoulkesFrobeniusCharacteristic
#print axioms FinalReviewed_FoulkesFrobeniusCharacteristic

theorem FinalReviewed_ThirdWeightPolynomials : (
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
) := by
  exact _root_.ThirdWeightPolynomials
#print axioms FinalReviewed_ThirdWeightPolynomials

theorem FinalReviewed_MackeyDoubleCosetMultiplicity : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  ∀ (color : Fin (a * b) → Fin 3),
    let L := Fin (a * b)
    let G := Equiv.Perm L
    let K : Subgroup G := TauCeti.fiberSubgroup color
    let reindex : Fin b × Fin a ≃ L :=
      Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
    let H : Subgroup G :=
      MonoidHom.range (MonoidHom.comp (Equiv.permCongrHom reindex).toMonoidHom
        (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
    let P : FDRep Complex G :=
      FDRep.of (Representation.ofMulAction Complex G (HasQuotient.Quotient G K))
    let F : FDRep Complex G :=
      TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep P) (TauCeti.ClassFunction.ofFDRep F) =
      (Nat.card (DoubleCoset.Quotient (↑K : Set G) (↑H : Set G)) : Complex)
) := by
  exact _root_.MackeyDoubleCosetMultiplicity
#print axioms FinalReviewed_MackeyDoubleCosetMultiplicity

theorem FinalReviewed_ParabolicIntersectionMatrices : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let N := a * b
  let L := Fin N
  let G := Equiv.Perm L
  ∀ colour : L → Fin 3,
    let reindex : Fin b × Fin a ≃ L :=
      Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
    let block : L → Fin b := fun x => (Equiv.symm reindex x).1
    let K : Subgroup G := TauCeti.fiberSubgroup colour
    let P : Subgroup G := TauCeti.fiberSubgroup block
    let H : Subgroup G :=
      MonoidHom.range (MonoidHom.comp
        (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
        (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
    let rows : Fin 3 → Finset L := fun i =>
      Finset.filter (fun x => colour x = i) Finset.univ
    let blocks : Fin b → Finset L := fun j =>
      Finset.filter (fun x => block x = j) Finset.univ
    let Ordered := { M : Fin 3 → Fin b → Nat //
      (∀ i, Finset.sum Finset.univ (M i) = Finset.card (rows i)) ∧
      (∀ j, Finset.sum Finset.univ (fun i => M i j) = a) }
    let columnRel : Setoid Ordered :=
      { r := fun M M' => ∃ τ : Equiv.Perm (Fin b),
          ∀ i j, M.val i (τ j) = M'.val i j
        iseqv := {
          refl := fun _ => ⟨Equiv.refl (Fin b), fun _ _ => rfl⟩
          symm := fun {M _M'} ⟨τ, hτ⟩ =>
            ⟨Equiv.symm τ, fun i j =>
              Eq.trans (Eq.symm (hτ i (Equiv.symm τ j)))
                (congrArg (M.val i) (Equiv.apply_symm_apply τ j))⟩
          trans := fun {_M _M' _M''} ⟨τ, hτ⟩ ⟨υ, hυ⟩ =>
            ⟨Equiv.trans υ τ, fun i j => Eq.trans (hτ i (υ j)) (hυ i j)⟩ } }
    P ≤ H ∧
      ∃ (ordered : DoubleCoset.Quotient (K : Set G) (P : Set G) ≃ Ordered)
        (unordered : DoubleCoset.Quotient (K : Set G) (H : Set G) ≃ Quotient columnRel),
        (∀ (g : G) i j, (ordered (DoubleCoset.mk K P g)).val i j =
          Finset.card (rows i ∩ Finset.map (Equiv.toEmbedding g) (blocks j))) ∧
        (∀ g : G, unordered (DoubleCoset.mk K H g) =
          Quotient.mk columnRel (ordered (DoubleCoset.mk K P g)))
) := by
  exact _root_.ParabolicIntersectionMatrices
#print axioms FinalReviewed_ParabolicIntersectionMatrices

theorem FinalReviewed_UnorderedIntersectionTripleWeights : (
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
) := by
  exact _root_.UnorderedIntersectionTripleWeights
#print axioms FinalReviewed_UnorderedIntersectionTripleWeights

theorem FinalReviewed_LowThirdWeightFormulas : (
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
  let qInteger : Nat → Polynomial Rat :=
    fun s => Finset.sum (Finset.range s) (fun j => q ^ j)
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
  thirdWeight 0 = toComplex (P b a) ∧
    thirdWeight 1 = toComplex (qInteger a * P (b - 1) a) ∧
    thirdWeight 2 =
      toComplex (qInteger (a - 1) * P (b - 1) a + gaussian (a + 1) 2 * P (b - 2) a)
) := by
  exact _root_.LowThirdWeightFormulas
#print axioms FinalReviewed_LowThirdWeightFormulas

theorem FinalReviewed_UnorderedCoordinatePairGeneratingFunction : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let q : Polynomial Rat := Polynomial.X
  let qInteger : Nat → Polynomial Rat :=
    fun s => Finset.sum (Finset.range s) (fun j => q ^ j)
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
  let Triple := { t : Fin 3 → Fin (a + 1) //
    Finset.sum Finset.univ (fun i => (t i).val) = a }
  let coordinateSum (n : Nat) (i : Fin 3) (m : Sym Triple n) : Int :=
    Multiset.sum (Multiset.map (fun t : Triple => Int.ofNat (t.val i).val) (Sym.toMultiset m))
  let withThird (n k : Nat) (m : Sym Triple n) : Multiset Triple :=
    Multiset.filter (fun t : Triple => (t.val 2).val = k) (Sym.toMultiset m)
  let thirdCount (n k : Nat) (m : Sym Triple n) : Nat :=
    Multiset.card (withThird n k m)
  let tripleTerm (n : Nat) (m : Sym Triple n) : Polynomial Rat :=
    q ^ (coordinateSum n 1 m).toNat
  let oneTwo (m : Sym Triple b) : Prop :=
    thirdCount b 2 m = 1 ∧ thirdCount b 0 m = b - 1
  let twoOnes (m : Sym Triple b) : Prop :=
    thirdCount b 1 m = 2 ∧ thirdCount b 0 m = b - 2
  let pairs : Finset (Fin a × Fin a) :=
    Finset.filter (fun p : Fin a × Fin a => p.1 ≤ p.2) Finset.univ
  let pairTerm (p : Fin a × Fin a) : Polynomial Rat := q ^ (p.1.val + p.2.val)
  let pairPolynomial := Finset.sum pairs pairTerm
  (∀ m : Sym Triple b, coordinateSum b 2 m = 2 ↔ oneTwo m ∨ twoOnes m) ∧
  Finset.sum (Finset.filter oneTwo Finset.univ) (tripleTerm b) =
    qInteger (a - 1) * P (b - 1) a ∧
  (∀ m : Sym Triple b, twoOnes m →
    ∃! p : Fin a × Fin a, p ∈ pairs ∧
      Multiset.map (fun t : Triple => (t.val 1).val) (withThird b 1 m) =
        Multiset.ofList [p.1.val, p.2.val]) ∧
  pairPolynomial = gaussian (a + 1) 2 ∧
  (∀ j : Fin a, pairTerm (j, j) = q ^ (2 * j.val)) ∧
  Finset.sum (Finset.filter (fun m : Sym Triple (b - 2) =>
    coordinateSum (b - 2) 2 m = 0) Finset.univ) (tripleTerm (b - 2)) = P (b - 2) a ∧
  Finset.sum (Finset.filter twoOnes Finset.univ) (tripleTerm b) =
    pairPolynomial * P (b - 2) a
) := by
  exact _root_.UnorderedCoordinatePairGeneratingFunction
#print axioms FinalReviewed_UnorderedCoordinatePairGeneratingFunction

theorem FinalReviewed_WeylAlternation : (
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
) := by
  exact _root_.WeylAlternation
#print axioms FinalReviewed_WeylAlternation

theorem FinalReviewed_SixTermWeylExpansion : (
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
) := by
  exact _root_.SixTermWeylExpansion
#print axioms FinalReviewed_SixTermWeylExpansion

theorem FinalReviewed_ThreeVariableSchurSpecialization : (
∀ (n d : Nat) (_hThree : 3 ≤ d) (hDegree : n ≤ d)
    (p : TauCeti.symmetricHomogeneousSubmodule (Fin d) Complex n),
  ∃ q : TauCeti.symmetricHomogeneousSubmodule (Fin 3) Complex n,
    (q : MvPolynomial (Fin 3) Complex) =
      MvPolynomial.aeval
        (fun i : Fin d =>
          if hi : i.val < 3 then MvPolynomial.X (⟨i.val, hi⟩ : Fin 3) else 0)
        (p : MvPolynomial (Fin d) Complex) ∧
    ∀ μ : {ν : Nat.Partition n // Multiset.card (Nat.Partition.parts ν) ≤ Fintype.card (Fin 3)},
      (TauCeti.schurPolyBasis (Fin 3) Complex n).repr q μ =
        (TauCeti.schurPolyBasis (Fin d) Complex n).repr p
          ⟨μ.val, by simpa only [Fintype.card_fin] using
            Nat.le_trans (Nat.Partition.card_parts_le μ.val) hDegree⟩
) := by
  exact _root_.ThreeVariableSchurSpecialization
#print axioms FinalReviewed_ThreeVariableSchurSpecialization

theorem FinalReviewed_GaussianSimplification : (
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
  let toComplex := Polynomial.map (Rat.castHom Complex)
  let q : Polynomial Complex := Polynomial.X
  q * thirdWeight 2 - (q + 1) * thirdWeight 1 + thirdWeight 0 =
    q ^ 3 * toComplex (gaussian (b - 1) 2) * toComplex (gaussian (a + b - 2) b)
) := by
  exact _root_.GaussianSimplification
#print axioms FinalReviewed_GaussianSimplification

theorem FinalReviewed_GaussianRationalIdentities : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let qInteger : Nat → Polynomial Rat :=
    fun s => Finset.sum (Finset.range s) (fun j => (Polynomial.X : Polynomial Rat) ^ j)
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
  let embed := algebraMap (Polynomial Rat) (FractionRing (Polynomial Rat))
  let q := embed Polynomial.X
  embed (qInteger (a - 1) * P (b - 1) a + gaussian (a + 1) 2 * P (b - 2) a)
      - (1 + q⁻¹) * embed (qInteger a * P (b - 1) a)
      + q⁻¹ * embed (P b a)
    = embed ((Polynomial.X : Polynomial Rat) ^ 2 * gaussian (b - 1) 2 *
        gaussian (a + b - 2) b)
) := by
  exact _root_.GaussianRationalIdentities
#print axioms FinalReviewed_GaussianRationalIdentities

theorem FinalReviewed_KohTreeType : (
let Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
let Branch := fun label : Label => Fin label.1
let Tree := WType Branch
let nodeRule := fun (label : Label) (childTypes : Branch label → Nat → Nat → Prop)
    (n k : Nat) =>
  let arity := label.1
  let c := label.2.1
  let d := label.2.2.1
  let parts := Nat.Partition.parts label.2.2.2
  c = n ∧ d = k ∧
    (if arity = 0 then
      d = 1 ∧ parts = {1}
    else
      2 ≤ d ∧
      let sizes := Multiset.toFinset parts
      ∃ h : Finset.card sizes = arity, ∀ i : Branch label,
        let j := Finset.orderEmbOfFin sizes h i
        let columnSum := Finset.sum (Finset.range j) (fun h =>
          Multiset.card (Multiset.filter (fun p => h < p) parts))
        let childC := (Int.ofNat c + 2) * Int.ofNat j - 2 * Int.ofNat columnSum
        0 ≤ childC ∧ childTypes i (Int.toNat childC) (Multiset.count j parts))
let isKohTree : Tree → Nat → Nat → Prop :=
  WType.elim (Nat → Nat → Prop) (fun node => nodeRule node.1 node.2)
let leafLabel : Tree → Option Nat := fun tree =>
  let label := (WType.toSigma tree).1
  if label.1 = 0 then Option.some label.2.1 else Option.none
∀ (n k c d arity : Nat) (mu : Nat.Partition d) (children : Fin arity → Tree),
  let label : Label := (arity, c, ⟨d, mu⟩)
  let tree : Tree := WType.mk label children
  (isKohTree tree n k ↔ nodeRule label (fun i => isKohTree (children i)) n k) ∧
    leafLabel tree = (if arity = 0 then Option.some c else Option.none)
) := by
  exact _root_.KohTreeType
#print axioms FinalReviewed_KohTreeType

theorem FinalReviewed_KohTreeExpansion : (
let Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
let Branch := fun label : Label => Fin label.1
let Tree := WType Branch
let nodeRule := fun (label : Label) (childTypes : Branch label → Nat → Nat → Prop)
    (n k : Nat) =>
  let arity := label.1
  let c := label.2.1
  let d := label.2.2.1
  let parts := Nat.Partition.parts label.2.2.2
  c = n ∧ d = k ∧
    (if arity = 0 then
      d = 1 ∧ parts = {1}
    else
      2 ≤ d ∧
      let sizes := Multiset.toFinset parts
      ∃ h : Finset.card sizes = arity, ∀ i : Branch label,
        let j := Finset.orderEmbOfFin sizes h i
        let columnSum := Finset.sum (Finset.range j) (fun h =>
          Multiset.card (Multiset.filter (fun p => h < p) parts))
        let childC := (Int.ofNat c + 2) * Int.ofNat j - 2 * Int.ofNat columnSum
        0 ≤ childC ∧ childTypes i (Int.toNat childC) (Multiset.count j parts))
let isKohTree : Tree → Nat → Nat → Prop :=
  WType.elim (Nat → Nat → Prop) (fun node => nodeRule node.1 node.2)
let qInteger : Nat → Polynomial Rat :=
  fun s => Finset.sum (Finset.range s) (fun i => (Polynomial.X : Polynomial Rat) ^ i)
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
let leafLabels : Tree → Multiset Nat :=
  WType.elim (Multiset Nat) (fun node =>
    if node.1.1 = 0 then {node.1.2.1}
    else Finset.sum (Finset.univ : Finset (Branch node.1)) node.2)
∀ n k : Nat, 1 ≤ k →
  ∃ trees : Finset Tree,
    (∀ T : Tree, T ∈ trees ↔ isKohTree T n k) ∧
    (∀ T ∈ trees, ∃ shift : Nat, 2 * shift + Multiset.sum (leafLabels T) = n * k) ∧
    gaussian (n + k) k =
      Finset.sum trees (fun T =>
        (Polynomial.X : Polynomial Rat) ^ ((n * k - Multiset.sum (leafLabels T)) / 2) *
          Multiset.prod (Multiset.map (fun d => qInteger (d + 1)) (leafLabels T)))
) := by
  exact _root_.KohTreeExpansion
#print axioms FinalReviewed_KohTreeExpansion

theorem FinalReviewed_MarkedKohTreePairs : (
let Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
let Branch := fun label : Label => Fin label.1
let Tree := WType Branch
let nodeRule := fun (label : Label) (childTypes : Branch label → Nat → Nat → Prop)
    (n k : Nat) =>
  let arity := label.1
  let c := label.2.1
  let d := label.2.2.1
  let parts := Nat.Partition.parts label.2.2.2
  c = n ∧ d = k ∧
    (if arity = 0 then
      d = 1 ∧ parts = {1}
    else
      2 ≤ d ∧
      let sizes := Multiset.toFinset parts
      ∃ h : Finset.card sizes = arity, ∀ i : Branch label,
        let j := Finset.orderEmbOfFin sizes h i
        let columnSum := Finset.sum (Finset.range j) (fun h =>
          Multiset.card (Multiset.filter (fun p => h < p) parts))
        let childC := (Int.ofNat c + 2) * Int.ofNat j - 2 * Int.ofNat columnSum
        0 ≤ childC ∧ childTypes i (Int.toNat childC) (Multiset.count j parts))
let isKohTree : Tree → Nat → Nat → Prop :=
  WType.elim (Nat → Nat → Prop) (fun node => nodeRule node.1 node.2)
let leafLabels : Tree → List Nat :=
  WType.elim (List Nat) (fun node =>
    if node.1.1 = 0 then [node.1.2.1]
    else List.flatten (List.ofFn node.2))
let admissible := fun (labels : List Nat) (marks : List Int) (D t : Int) =>
  List.length marks = List.length labels ∧
    List.head? marks = Option.some 0 ∧
    (∃ shift : Nat, 2 * Int.ofNat shift + Int.ofNat (List.sum labels) = D ∧
      List.getLast? marks = Option.some (t - Int.ofNat shift)) ∧
    (∀ i : Nat, i + 1 < List.length labels →
      let k := List.getD marks i 0
      let next := List.getD marks (i + 1) 0
      k ≤ next ∧
        next - k ≤ min (Int.ofNat (List.sum (List.take (i + 1) labels)) - 2 * k)
          (Int.ofNat (List.getD labels (i + 1) 0)))
∀ a b r : Nat, 4 ≤ a → 4 ≤ b → 2 ≤ r → 2 * r + 2 ≤ a * b →
  let D := Int.ofNat (a * b) - 6
  let t := Int.ofNat r - 2
  ∃ markedPairs : Finset (Tree × Tree × List Int),
    ∀ (first second : Tree) (marks : List Int),
      (first, second, marks) ∈ markedPairs ↔
        isKohTree first (b - 3) 2 ∧ isKohTree second (a - 2) b ∧
          admissible (leafLabels first ++ leafLabels second) marks D t
) := by
  exact _root_.MarkedKohTreePairs
#print axioms FinalReviewed_MarkedKohTreePairs

theorem FinalReviewed_PositiveCountingRule : (
let Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
let Branch := fun label : Label => Fin label.1
let Tree := WType Branch
let nodeRule := fun (label : Label) (childTypes : Branch label → Nat → Nat → Prop)
    (n k : Nat) =>
  let arity := label.1
  let c := label.2.1
  let d := label.2.2.1
  let parts := Nat.Partition.parts label.2.2.2
  c = n ∧ d = k ∧
    (if arity = 0 then
      d = 1 ∧ parts = {1}
    else
      2 ≤ d ∧
      let sizes := Multiset.toFinset parts
      ∃ h : Finset.card sizes = arity, ∀ i : Branch label,
        let j := Finset.orderEmbOfFin sizes h i
        let columnSum := Finset.sum (Finset.range j) (fun h =>
          Multiset.card (Multiset.filter (fun p => h < p) parts))
        let childC := (Int.ofNat c + 2) * Int.ofNat j - 2 * Int.ofNat columnSum
        0 ≤ childC ∧ childTypes i (Int.toNat childC) (Multiset.count j parts))
let isKohTree : Tree → Nat → Nat → Prop :=
  WType.elim (Nat → Nat → Prop) (fun node => nodeRule node.1 node.2)
let leafLabels : Tree → List Nat :=
  WType.elim (List Nat) (fun node =>
    if node.1.1 = 0 then [node.1.2.1]
    else List.flatten (List.ofFn node.2))
let admissible := fun (labels : List Nat) (marks : List Int) (D t : Int) =>
  List.length marks = List.length labels ∧
    List.head? marks = Option.some 0 ∧
    (∃ shift : Nat, 2 * Int.ofNat shift + Int.ofNat (List.sum labels) = D ∧
      List.getLast? marks = Option.some (t - Int.ofNat shift)) ∧
    (∀ i : Nat, i + 1 < List.length labels →
      let k := List.getD marks i 0
      let next := List.getD marks (i + 1) 0
      k ≤ next ∧
        next - k ≤ Min.min (Int.ofNat (List.sum (List.take (i + 1) labels)) - 2 * k)
          (Int.ofNat (List.getD labels (i + 1) 0)))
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
    Equiv.trans _root_.finProdFinEquiv (_root_.finCongr (Nat.mul_comm b a))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
  let F : FDRep Complex G :=
    TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
  let m : Nat := Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
  let D := Int.ofNat (a * b) - 6
  let t := Int.ofNat r - 2
  ∃ markedPairs : Finset (Tree × Tree × List Int),
    (∀ (first second : Tree) (marks : List Int),
      (first, second, marks) ∈ markedPairs ↔
        isKohTree first (b - 3) 2 ∧ isKohTree second (a - 2) b ∧
          admissible (leafLabels first ++ leafLabels second) marks D t) ∧
    m = Finset.card markedPairs
) := by
  exact _root_.PositiveCountingRule
#print axioms FinalReviewed_PositiveCountingRule

theorem FinalReviewed_QIntegerProductMarkingIdentity : (
let Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
let Branch := fun label : Label => Fin label.1
let Tree := WType Branch
let nodeRule := fun (label : Label) (childTypes : Branch label → Nat → Nat → Prop)
    (n k : Nat) =>
  let arity := label.1
  let c := label.2.1
  let d := label.2.2.1
  let parts := Nat.Partition.parts label.2.2.2
  c = n ∧ d = k ∧
    (if arity = 0 then
      d = 1 ∧ parts = {1}
    else
      2 ≤ d ∧
      let sizes := Multiset.toFinset parts
      ∃ h : Finset.card sizes = arity, ∀ i : Branch label,
        let j := Finset.orderEmbOfFin sizes h i
        let columnSum := Finset.sum (Finset.range j) (fun h =>
          Multiset.card (Multiset.filter (fun p => h < p) parts))
        let childC := (Int.ofNat c + 2) * Int.ofNat j - 2 * Int.ofNat columnSum
        0 ≤ childC ∧ childTypes i (Int.toNat childC) (Multiset.count j parts))
let isKohTree : Tree → Nat → Nat → Prop :=
  WType.elim (Nat → Nat → Prop) (fun node => nodeRule node.1 node.2)
let leafLabels : Tree → List Nat :=
  WType.elim (List Nat) (fun node =>
    if node.1.1 = 0 then [node.1.2.1]
    else List.flatten (List.ofFn node.2))
let admissible := fun (labels : List Nat) (marks : List Int) (D t : Int) =>
  List.length marks = List.length labels ∧
    List.head? marks = Option.some 0 ∧
    (∃ shift : Nat, 2 * Int.ofNat shift + Int.ofNat (List.sum labels) = D ∧
      List.getLast? marks = Option.some (t - Int.ofNat shift)) ∧
    (∀ i : Nat, i + 1 < List.length labels →
      let k := List.getD marks i 0
      let next := List.getD marks (i + 1) 0
      k ≤ next ∧
        next - k ≤ min (Int.ofNat (List.sum (List.take (i + 1) labels)) - 2 * k)
          (Int.ofNat (List.getD labels (i + 1) 0)))
let qInteger : Nat → Polynomial Rat :=
  fun s => Finset.sum (Finset.range s) (fun j => (Polynomial.X : Polynomial Rat) ^ j)
∀ a b r : Nat, 4 ≤ a → 4 ≤ b → 2 ≤ r → 2 * r + 2 ≤ a * b →
  ∀ first second : Tree,
    isKohTree first (b - 3) 2 → isKohTree second (a - 2) b →
    let labels := leafLabels first ++ leafLabels second
    let D := Int.ofNat (a * b) - 6
    let t := Int.ofNat r - 2
    let product := List.prod (List.map (fun d => qInteger (d + 1)) labels)
    ∃ shift : Nat, 2 * Int.ofNat shift + Int.ofNat (List.sum labels) = D ∧
      ∃ markings : Finset (List Int),
        (∀ marks : List Int, marks ∈ markings ↔ admissible labels marks D t) ∧
        (let degree := t - Int.ofNat shift
         if degree < 0 then 0
         else AddMonoidAlgebra.coeff ((1 - Polynomial.X) * product) (Int.toNat degree))
          = (Finset.card markings : Rat)
) := by
  exact _root_.QIntegerProductMarkingIdentity
#print axioms FinalReviewed_QIntegerProductMarkingIdentity

theorem FinalReviewed_BlockSizeFourPairCount : (
∀ (b r : Nat) (hb : 4 ≤ b) (hr : 2 ≤ r) (hupper : r ≤ 2 * b - 1),
  let N := 4 * b
  let first := N - r - 2
  let shape : Nat.Partition N :=
    Nat.Partition.ofSums N (↑[first, r, 2] : Multiset Nat) (by
      simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
      dsimp only [first, N]
      omega)
  let G := Equiv.Perm (Fin N)
  let reindex : Fin b × Fin 4 ≃ Fin N :=
    Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b 4))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin 4)) (Fin b) (Fin 4)))
  let F : FDRep Complex G :=
    TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
  let pairs : Finset (Nat × Nat) :=
    Finset.filter (fun p : Nat × Nat =>
      let t : Int := (r : Int) - 2 - 2 * (p.1 : Int) - 2 * (p.2 : Int)
      0 ≤ t ∧ t ≤ Min.min (2 * (b : Int) - 6 - 4 * (p.1 : Int))
        (2 * (b : Int) - 4 * (p.2 : Int)))
      (Finset.product (Finset.range ((b - 3) / 2 + 1)) (Finset.range (b / 2 + 1)))
  Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F) = Finset.card pairs
) := by
  exact _root_.BlockSizeFourPairCount
#print axioms FinalReviewed_BlockSizeFourPairCount

theorem FinalReviewed_TwoRowRectangleChainDecomposition : (
let qInteger : Nat → Polynomial Rat :=
  fun s => Finset.sum (Finset.range s) (fun i => (Polynomial.X : Polynomial Rat) ^ i)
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
let q : Polynomial Rat := Polynomial.X
∀ c : Nat,
  let rectangle : Finset (Nat × Nat) :=
    Finset.filter (fun p : Nat × Nat => p.2 ≤ p.1)
      (Finset.product (Finset.Icc 0 c) (Finset.Icc 0 c))
  let indices := Finset.range (c / 2 + 1)
  let chain : Nat → Finset (Nat × Nat) := fun j =>
    Finset.image (fun x => (x, j)) (Finset.Icc j (c - j)) ∪
      Finset.image (fun y => (c - j, y)) (Finset.Ioc j (c - j))
  (∀ (p : Nat × Nat) (j : Nat),
    (j ∈ indices ∧ p ∈ chain j) ↔
      p ∈ rectangle ∧ j = Min.min p.2 (c - p.1)) ∧
  (∀ j ∈ indices,
    IsChain (fun p r : Nat × Nat => p.1 ≤ r.1 ∧ p.2 ≤ r.2) (↑(chain j) : Set (Nat × Nat)) ∧
      Finset.sum (chain j) (fun p => q ^ (p.1 + p.2)) =
        q ^ (2 * j) * qInteger (2 * c - 4 * j + 1)) ∧
  gaussian (c + 2) 2 =
    Finset.sum indices (fun j => q ^ (2 * j) * qInteger (2 * c - 4 * j + 1))
) := by
  exact _root_.TwoRowRectangleChainDecomposition
#print axioms FinalReviewed_TwoRowRectangleChainDecomposition

theorem FinalReviewed_QIntegerProductDecomposition : (
let qInteger : Nat → Polynomial Rat :=
  fun s => Finset.sum (Finset.range s) (fun j => (Polynomial.X : Polynomial Rat) ^ j)
∀ L M : Nat,
  qInteger (L + 1) * qInteger (M + 1) =
    Finset.sum (Finset.Icc 0 (Nat.min L M))
      (fun i => (Polynomial.X : Polynomial Rat) ^ i * qInteger (L + M - 2 * i + 1))
) := by
  exact _root_.QIntegerProductDecomposition
#print axioms FinalReviewed_QIntegerProductDecomposition

theorem FinalReviewed_RepeatedThirdWeightCorrection : (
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
) := by
  exact _root_.RepeatedThirdWeightCorrection
#print axioms FinalReviewed_RepeatedThirdWeightCorrection

theorem FinalReviewed_RepeatedWeightCounterexample : (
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
) := by
  exact _root_.RepeatedWeightCounterexample
#print axioms FinalReviewed_RepeatedWeightCounterexample

theorem FinalReviewed_SwapDifferenceCancellation : (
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
) := by
  exact _root_.SwapDifferenceCancellation
#print axioms FinalReviewed_SwapDifferenceCancellation

theorem FinalReviewed_ComplexSpechtModule :
    (_root_.ComplexSpechtModule : (
(n : Nat) → (shape : Nat.Partition n) →
  let D := YoungDiagram.ofPartition shape
  let G := Equiv.Perm (Fin D.card)
  let T := TauCeti.YoungTableau D
  let L := Set.Icc (1 : Nat) n
  let inversions {A : Type} [Fintype A] [LinearOrder A] (σ : Equiv.Perm A) :=
    Finset.univ.filter (fun p : A × A => p.1 < p.2 ∧ σ p.2 < σ p.1)
  let M := TauCeti.permutationModule (R := Complex) (TauCeti.shapePartition D)
  let B := G ⧸ TauCeti.youngSubgroup (TauCeti.shapePartition D)
  letI _decCol (t : T) : DecidablePred (fun g : G => g ∈ TauCeti.YoungTableau.colSubgroup t) :=
    Classical.decPred _
  Σ V : FDRep Complex (Equiv.Perm (Fin n)),
  Σ S : Subrepresentation M.ρ,
  Σ κ : T → MonoidAlgebra Complex G,
  Σ e : T → M.V,
  { ι : L ≃o Fin n //
    (∀ i : L, (ι i).val = i.val - 1) ∧
    (∀ σ : Equiv.Perm L,
      (inversions σ).map (ι.toEquiv.prodCongr ι.toEquiv).toEmbedding =
        inversions (ι.toEquiv.permCongr σ)) ∧
    (∀ σ : Equiv.Perm L,
      Equiv.Perm.sign (ι.toEquiv.permCongr σ) =
        Equiv.Perm.sign σ ∧
      Equiv.Perm.sign σ = (-1 : Intˣ) ^ (inversions σ).card) ∧
    (∀ σ : G, Equiv.Perm.sign σ = (-1 : Intˣ) ^ (inversions σ).card) ∧
    (∀ (σ : G) (t : T),
      TauCeti.YoungTableau.tabloid (TauCeti.YoungTableau.relabel σ t) =
        σ • TauCeti.YoungTableau.tabloid t) ∧
    (∀ (σ : G) (b : B),
      M.ρ σ (MonoidAlgebra.single b (1 : Complex)) =
        MonoidAlgebra.single (σ • b) (1 : Complex)) ∧
    (∀ t : T, κ t =
      Finset.sum Finset.univ (fun γ : TauCeti.YoungTableau.colSubgroup t =>
        ((Equiv.Perm.sign (γ : G) : Int) : Complex) • MonoidAlgebra.of Complex G (γ : G))) ∧
    (∀ t : T, e t =
      M.ρ.asAlgebraHom (κ t) (MonoidAlgebra.single (TauCeti.YoungTableau.tabloid t) 1)) ∧
    S.toSubmodule = Submodule.span Complex (Set.range e) ∧
    V = FDRep.of (S.toRepresentation.comp
      (finCongr (YoungDiagram.card_ofPartition shape).symm).permCongrHom.toMonoidHom) ∧
    (∀ t : T, TauCeti.YoungTableau.colSubgroup t ⊓ TauCeti.YoungTableau.rowSubgroup t = ⊥) ∧
    (∀ t : T, Function.Injective (fun γ : TauCeti.YoungTableau.colSubgroup t =>
      (γ : G) • TauCeti.YoungTableau.tabloid t)) ∧
    (∀ t : T, (MonoidAlgebra.coeff (e t) (TauCeti.YoungTableau.tabloid t) : Complex) = 1) ∧
    (∀ t : T, e t ≠ 0) ∧
    (n = 0 →
      (∀ σ : Equiv.Perm L, σ = 1 ∧ Equiv.Perm.sign σ = 1) ∧
      (∀ σ : Equiv.Perm (Fin n), σ = 1 ∧ Equiv.Perm.sign σ = 1) ∧
      (∃ t₀ : T, ∀ t : T, t = t₀) ∧
      (∀ t : T, TauCeti.YoungTableau.colSubgroup t = ⊥ ∧ κ t = 1 ∧
        e t = MonoidAlgebra.single (TauCeti.YoungTableau.tabloid t) (1 : Complex)) ∧
      Nonempty (S.toSubmodule ≃ₗ[Complex] Complex)) }
)) =
      (fun n shape => by
  classical
  let D := YoungDiagram.ofPartition shape
  let G := Equiv.Perm (Fin D.card)
  let T := TauCeti.YoungTableau D
  let L := Set.Icc (1 : Nat) n
  let M := TauCeti.permutationModule (R := Complex) (TauCeti.shapePartition D)
  let inversions {A : Type} [Fintype A] [LinearOrder A] (σ : Equiv.Perm A) :=
    Finset.univ.filter (fun p : A × A => p.1 < p.2 ∧ σ p.2 < σ p.1)
  let ι : L ≃o Fin n := {
    toEquiv := {
      toFun := fun i => ⟨i.val - 1, by
        have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
        omega⟩
      invFun := fun j => ⟨j.val + 1, by
        change 1 ≤ j.val + 1 ∧ j.val + 1 ≤ n
        have hj := j.isLt
        omega⟩
      left_inv := fun i => Subtype.ext (by
        change i.val - 1 + 1 = i.val
        have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
        omega)
      right_inv := fun j => Fin.ext (by simp) }
    map_rel_iff' := by
      intro i j
      change i.val - 1 ≤ j.val - 1 ↔ i.val ≤ j.val
      have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
      have hj : 1 ≤ j.val ∧ j.val ≤ n := j.property
      omega }
  have inversionMap (σ : Equiv.Perm L) :
      (inversions σ).map (ι.toEquiv.prodCongr ι.toEquiv).toEmbedding =
        inversions (ι.toEquiv.permCongr σ) := by
    apply Finset.ext
    intro p
    obtain ⟨⟨i, j⟩, rfl⟩ := (ι.toEquiv.prodCongr ι.toEquiv).surjective p
    simp [inversions, Finset.mem_map_equiv, Equiv.permCongr_apply, ι.lt_iff_lt]
  have signInversions (m : Nat) (σ : Equiv.Perm (Fin m)) :
      Equiv.Perm.sign σ = (-1 : Intˣ) ^ (inversions σ).card := by
    have upperSet (i : Fin m) :
        Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
      ext j
      simp
    have signProduct :
        Finset.prod Finset.univ (fun i : Fin m =>
          Finset.prod (Finset.Ioi i) (fun j => if σ i < σ j then (1 : Intˣ) else -1)) =
        Finset.prod (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2))
          (fun p => if σ p.1 < σ p.2 then (1 : Intˣ) else -1) := by
      rw [Finset.prod_filter, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl (fun i _ => by rw [upperSet i, Finset.prod_filter])
    have signFilter :
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).filter
          (fun p => ¬ σ p.1 < σ p.2) = inversions σ := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr (fun p _ => ?_)
      constructor
      · rintro ⟨hlt, hnot⟩
        have hne : σ p.1 ≠ σ p.2 := fun h => (ne_of_lt hlt) (σ.injective h)
        exact ⟨hlt, lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hne)⟩
      · rintro ⟨hlt, hgt⟩
        exact ⟨hlt, not_lt.mpr (le_of_lt hgt)⟩
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi, signProduct, Finset.prod_ite]
    simp only [Finset.prod_const_one, Finset.prod_const, one_mul]
    rw [signFilter]
  let κ : T → MonoidAlgebra Complex G :=
    TauCeti.YoungTableau.columnAntisymmetrizer (R := Complex)
  let e := TauCeti.YoungTableau.polytabloid (R := Complex) (μ := D)
  let S := TauCeti.spechtSubrepresentation (R := Complex) D
  let V := TauCeti.spechtModule (R := Complex) shape
  have eCoeff (t : T) : MonoidAlgebra.coeff (e t) (TauCeti.YoungTableau.tabloid t) = 1 :=
    TauCeti.YoungTableau.polytabloid_coeff_tabloid (R := Complex) t
  have eNonzero (t : T) : e t ≠ 0 :=
    TauCeti.YoungTableau.polytabloid_ne_zero (R := Complex) t
  refine ⟨V, S, κ, e, ι, fun _ => rfl, inversionMap, ?_,
    signInversions D.card, TauCeti.YoungTableau.tabloid_relabel,
    ?_, ?_, TauCeti.YoungTableau.polytabloid_def, TauCeti.spechtSubrepresentation_toSubmodule D,
    rfl, ?_, TauCeti.YoungTableau.smul_tabloid_injective, eCoeff, eNonzero, ?_⟩
  · intro σ
    refine ⟨Equiv.Perm.sign_permCongr ι.toEquiv σ, ?_⟩
    rw [← Equiv.Perm.sign_permCongr ι.toEquiv σ, signInversions n,
      ← inversionMap σ, Finset.card_map]
  · intro σ b
    exact Representation.ofMulAction_single σ b (1 : Complex)
  · intro t
    exact TauCeti.YoungTableau.columnAntisymmetrizer_def (R := Complex) t
  · intro t
    rw [inf_comm]
    exact TauCeti.YoungTableau.rowSubgroup_inf_colSubgroup_eq_bot t
  · intro hn
    have allPerm (σ : G) : σ = 1 := by
      apply Equiv.ext
      intro i
      have hc : D.card = n := YoungDiagram.card_ofPartition shape
      have hi := i.isLt
      omega
    have sameTableau (t u : T) : t = u := by
      obtain ⟨σ, hσ⟩ := TauCeti.YoungTableau.exists_relabel_eq t u
      simpa only [allPerm σ, TauCeti.YoungTableau.relabel_one] using hσ
    obtain ⟨t₀⟩ := TauCeti.YoungTableau.nonempty D
    refine ⟨?_, ?_, ⟨t₀, fun t => sameTableau t t₀⟩, ?_, ?_⟩
    · intro σ
      have hs : σ = 1 := by
        apply Equiv.ext
        intro i
        have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
        omega
      exact ⟨hs, by rw [hs, map_one]⟩
    · intro σ
      have hs : σ = 1 := by
        apply Equiv.ext
        intro i
        have hi := i.isLt
        omega
      exact ⟨hs, by rw [hs, map_one]⟩
    · intro t
      have hcol : TauCeti.YoungTableau.colSubgroup t = ⊥ := by
        apply le_antisymm _ bot_le
        intro σ _
        exact Subgroup.mem_bot.mpr (allPerm σ)
      exact ⟨hcol, TauCeti.YoungTableau.columnAntisymmetrizer_eq_one (R := Complex) t hcol,
        TauCeti.YoungTableau.polytabloid_eq_single_of_colSubgroup_eq_bot (R := Complex) t hcol⟩
    · let _ : Nonempty T := ⟨t₀⟩
      have hrange : Set.range e = {e t₀} :=
        Set.range_eq_singleton (fun t => congrArg e (sameTableau t t₀))
      have hspan : S.toSubmodule = Submodule.span Complex {e t₀} :=
        (TauCeti.spechtSubrepresentation_toSubmodule (R := Complex) D).trans
          (congrArg (Submodule.span Complex) hrange)
      exact ⟨(LinearEquiv.ofEq _ _ hspan).trans
        (LinearEquiv.coord Complex M.V (e t₀) (eNonzero t₀))⟩) := by
  rfl
#print axioms FinalReviewed_ComplexSpechtModule

theorem FinalReviewed_TrivialInductionCosetPermutation : (
∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
  Nonempty (CategoryTheory.Iso
    (TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex)))
    (FDRep.ofShrink (Representation.ofMulAction Complex G (HasQuotient.Quotient G H))))
) := by
  exact _root_.TrivialInductionCosetPermutation
#print axioms FinalReviewed_TrivialInductionCosetPermutation

theorem FinalReviewed_ComplexCharacterFrobeniusReciprocity : (
∀ (G : Type*) [Group G] [Fintype G] (H : Subgroup G),
  letI : Fintype H := Fintype.ofFinite H
  ∀ (W : FDRep Complex H) (V : FDRep Complex G),
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep W))
        (TauCeti.ClassFunction.ofFDRep V) =
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep W)
        (TauCeti.ClassFunction.ofFDRep (Subgroup.resFDRep H V))
) := by
  exact _root_.ComplexCharacterFrobeniusReciprocity
#print axioms FinalReviewed_ComplexCharacterFrobeniusReciprocity
