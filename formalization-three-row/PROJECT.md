# Project

## FoulkesPermutationModule: Foulkes permutation module and Specht multiplicity

Main result; compiled and axiom-checked.

### Article

Let $a,b\ge4$ be integers, $N=ab$, and let $F_b^a$ be the complex permutation module of $S_N$ on unordered partitions into $b$ blocks of size $a$. Thus
$F_b^a=\operatorname{Ind}_{S_a\wr S_b}^{S_N}\mathbf1$.
For a partition $\lambda$ of $N$, write $m_\lambda(a,b)$ for the multiplicity of the complex Specht module $S^\lambda$ in $F_b^a$.

[p. 1, §1, opening paragraph](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article, p. 1, §1, opening paragraph, gives this endpoint. The pinned defect ledger records no defect for it. The article reports that the publisher PDF of the Dörfler–Ikenmeyer–Panova paper was inaccessible. The ledger’s repeated-weight correction concerns individual formulas in the inspected preprints. The owner’s convention in input.request fixes multiplicity as the complex dimension of the equivariant Hom from the actual Specht module to the actual induced trivial module. The statement identifies that induced module with the complex permutation representation on unordered equal-sized block partitions under relabeling. It also identifies the two corresponding Specht Hom dimensions. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem FoulkesPermutationModule : ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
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
```

Immediate internal dependencies: ComplexSpechtModule, TrivialInductionCosetPermutation.

Existing repository dependencies: none.

Immediate external dependencies: TauComplexSpecht, TauImprimitiveWreath, MathlibOrbitStabilizer, TauFDRepOfShrinkEquiv, TauOfMulActionEquivCongr, TauLinearEquivToFDRepIso, MathlibLinearHomCongr (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FoulkesPermutationModule.json), [proof](FoulkesThreeRow/FoulkesPermutationModule.lean), [compilation evidence](evidence/FoulkesPermutationModule-compile.json).

## GaussianRectangleEnumeration: Gaussian polynomial and rectangle enumeration

Main result; compiled and axiom-checked.

### Article

Write $[s]_q=1+q+\cdots+q^{s-1}$ and
\[
 \begin{bmatrix}u\\v\end{bmatrix}_q=\prod_{i=1}^{v}\frac{1-q^{u-v+i}}{1-q^i}\quad(0\le v\le u).
\]
This Gaussian polynomial enumerates partitions in a $v\times(u-v)$ rectangle by size. Put $P_{b,a}=\begin{bmatrix}a+b\\b\end{bmatrix}_q$.

[p. 1, §1, conventions before Theorem 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 1, §1, conventions before Theorem 1. The pinned defect ledger has no entry for this endpoint. The owner’s polynomial convention is implemented in ℚ[X], and the quotient product is read in ℚ(q). The polynomial is the planned AxiomMath q-Pascal polynomial over ℤ mapped to ℚ. The local q-integer is the geometric sum. For P_{b,a}, the coefficient at n counts the partitions of n with at most b parts and every part at most a. Taking b = v and a = u − v gives every rectangle in the article. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem GaussianRectangleEnumeration : let _qInteger : Nat → Polynomial Rat :=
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
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: AxiomMathGaussianPolynomial, MathlibFractionField (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/GaussianRectangleEnumeration.json), [proof](FoulkesThreeRow/GaussianRectangleEnumeration.lean), [compilation evidence](evidence/GaussianRectangleEnumeration-compile.json).

## GaussianProductMultiplicity: Gaussian-product coefficient formula

Main result; compiled and axiom-checked.

### Article

If $2\le r\le\lfloor(N-2)/2\rfloor$ and $\lambda=(N-r-2,r,2)$, then
\[
 \boxed{\displaystyle
 m_\lambda(a,b)=[q^{r-2}](1-q)\begin{bmatrix}b-1\\2\end{bmatrix}_q\begin{bmatrix}a+b-2\\b\end{bmatrix}_q.}
\]

[p. 1, §1, Theorem 1 (thm:product), with §1 opening conventions](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned article, p. 1, §1, Theorem 1 (thm:product), supplies the statement and the surrounding conventions. The pinned TeX matches the owner’s SHA256, and the pinned defect ledger reports no defect or missing correction for this theorem. The repeated-weight correction concerns the inspected Dörfler–Ikenmeyer–Panova preprints and is already included in Xiao’s Lemma 2. The article records that their publisher PDF was inaccessible. The owner’s input.request specifies the dimension of equivariant Hom from the actual complex Specht module of shape (ab − r − 2, r, 2) to the induced trivial module of the imprimitive wreath subgroup acting on Fin b × Fin a. The upper bound on r is written as 2*r + 2 ≤ a*b. The Gaussian polynomials use the same q-Pascal recurrence as GaussianSimplification and are mapped into ℂ[q], where the natural-number multiplicity is compared with the coefficient at r − 2. The general decomposition problem remains open, and worldwide novelty for this partial family remains unconfirmed. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf#page=1 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem GaussianProductMultiplicity : ∀ (a b r : Nat) (_ha : 4 ≤ a) (_hb : 4 ≤ b) (hr : 2 ≤ r)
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
```

Immediate internal dependencies: WeylAlternation, GaussianSimplification.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolyCoeffShift, MathlibPolyCoeffXPowerShift (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/GaussianProductMultiplicity.json), [proof](FoulkesThreeRow/GaussianProductMultiplicity.lean), [compilation evidence](evidence/GaussianProductMultiplicity-compile.json).

## FoulkesFrobeniusCharacteristic: Frobenius characteristic of the Foulkes module

Main result; compiled and axiom-checked.

### Article

The Frobenius characteristic of $F_b^a$ is $h_b[h_a]$.

[p. 2, §2, opening paragraph](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article gives the identity in the opening sentence of §2 on p. 2, with the hypotheses and Foulkes module convention of §1. The pinned defect report records no defect for this endpoint. The article reports that the Dörfler–Ikenmeyer–Panova publisher PDF was inaccessible. The ledger’s repeated-weight correction concerns the individual coefficient formulas in the inspected preprints. The left side gives the Frobenius characteristic of the actual induced trivial complex representation in every finite alphabet, including three variables. It agrees with TauCeti.frobeniusCharacteristic when the alphabet has at least ab letters. The owner’s convention in input.request fixes the multiplicity as the complex dimension of equivariant Hom from the actual Specht module to the Foulkes module. Symmetry of TauCeti’s character pairing identifies its Schur coefficient with the dimension in that direction. On the right, the degree-a monomials are indexed by Sym σ a and substituted into the complete homogeneous polynomial h_b. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem FoulkesFrobeniusCharacteristic : ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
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
```

Immediate internal dependencies: FoulkesPermutationModule.

Existing repository dependencies: none.

Immediate external dependencies: TauFrobeniusSchur, TauFrobeniusCycleAverage, TauPermCharacter, TauImprimitiveWreath, TauCompleteHomogeneousCycleAverage, MathlibSymmetricPolynomials, TauFDRepOfShrinkEquiv, TauOrderedColourPowerSum, MathlibBurnsideFixedCounts, TauMultisetVariableMonomial, TauFiniteFibreMultisetMethods, TauFiniteInduction, TauTrivialInduction, MathlibRepresentationCharacterIso, TauFDRepCharacterRho (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FoulkesFrobeniusCharacteristic.json), [proof](FoulkesThreeRow/FoulkesFrobeniusCharacteristic.lean), [compilation evidence](evidence/FoulkesFrobeniusCharacteristic-compile.json).

## ThirdWeightPolynomials: Monomial coefficients and third-weight generating polynomials

Main result; compiled and axiom-checked.

### Article

The Frobenius characteristic of $F_b^a$ is $h_b[h_a]$. In three variables, let $M_c(s)$ be the coefficient of $x_1^{N-s-c}x_2^s x_3^c$, with a negative exponent giving zero, and set $M_c(q)=\sum_s M_c(s)q^s$.

[p. 2, §2, opening paragraph](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article gives this endpoint in the opening paragraph of §2 on p. 2, under the hypotheses a, b ≥ 4 and N = ab from §1. The pinned defect ledger contains no finding for this endpoint. Its repeated-weight correction concerns the individual formulas in the inspected Dörfler–Ikenmeyer–Panova preprints. The article records that their publisher PDF was inaccessible. The owner’s convention in input.request is reflected in the actual induced trivial complex module for the imprimitive wreath action on Fin b × Fin a and the actual complex Specht characters in its Frobenius characteristic. The equality uses the same Schur expansion as FoulkesFrobeniusCharacteristic in every finite alphabet, with the three-variable coefficients taken at indices 0, 1 and 2. Integer indices implement the zero convention for any negative exponent. The sum in Polynomial Complex uses 0 ≤ s ≤ N because every term outside that interval has a negative exponent under the article’s convention. Its coefficients recover M_c(s), extended by zero at negative s. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem ThirdWeightPolynomials : ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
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
```

Immediate internal dependencies: FoulkesFrobeniusCharacteristic.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolynomialCoeffMonomialApply (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ThirdWeightPolynomials.json), [proof](FoulkesThreeRow/ThirdWeightPolynomials.lean), [compilation evidence](evidence/ThirdWeightPolynomials-compile.json).

## MackeyDoubleCosetMultiplicity: Permutation character multiplicity as a double-coset count

Main result; compiled and axiom-checked.

### Article

Fix a partition of the letters into three color classes and let $K$ be its Young subgroup. The multiplicity of its permutation character against $F_b^a$ is the number of double cosets $K\backslash S_N/(S_a\wr S_b)$, by finite-group Mackey theory and Frobenius reciprocity.

[p. 2, §2, orbit description preceding Lemma 2](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article gives this result on p. 2, §2, in the orbit description preceding Lemma 2. The pinned defect ledger has no entry for this endpoint. The article records that the Dörfler–Ikenmeyer–Panova publisher PDF was inaccessible. The three labeled color classes are the fibers of the coloring, with empty fibers allowed as in the zero-weight cases in §2. The left side is the complex character pairing of the Young coset permutation module and the actual Foulkes induced module. The owner’s convention in input.request uses the imprimitive wreath action on the Fin b block positions. If the pairing is expressed as the dimension of Hom from the Young permutation module to the Foulkes module, the owner’s clarification about TauCeti’s reversed Hom arguments calls for using pairing symmetry. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem MackeyDoubleCosetMultiplicity : ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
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
```

Immediate internal dependencies: FoulkesPermutationModule, ComplexCharacterFrobeniusReciprocity, TrivialInductionCosetPermutation.

Existing repository dependencies: none.

Immediate external dependencies: OwnerOrdinaryMackey, TauReverseFrobeniusReciprocity, TauNormalizedFDRepPairing, TauCharacterOfShrink, TauPermCharacter, TauDiagonalDoubleCosetSlice, TauProductFixedPointCount, TauDoubleCosetPairingBurnsideSource, MathlibBurnsideFixedPointSum (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/MackeyDoubleCosetMultiplicity.json), [proof](FoulkesThreeRow/MackeyDoubleCosetMultiplicity.lean), [compilation evidence](evidence/MackeyDoubleCosetMultiplicity-compile.json).

## ParabolicIntersectionMatrices: Intersection matrices and forgetting column order

Main result; compiled and axiom-checked.

### Article

Start with the ordered parabolic base $P=S_a^b$. Its double cosets are nonnegative intersection matrices with prescribed row and column sums. Passing to $P\rtimes S_b$ forgets column order.

[p. 2, §2, orbit description preceding Lemma 2](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article, p. 2, §2, gives the intersection-matrix classification and its descent from ordered blocks to unordered blocks. The defect ledger records no defect or missing correction for this endpoint. The article records that the Dörfler–Ikenmeyer–Panova publisher PDF was inaccessible. The ledger’s repeated-weight correction concerns separate individual-weight formulas in the inspected preprints. The owner’s clarification in input.request fixes the ordered parabolic base as the subgroup preserving each standard block and the full imprimitive wreath subgroup as the one with top permutations on Fin b. The color map allows empty color fibers, which give zero rows. The ordered equivalence sends each representative to its intersection cardinalities. The unordered equivalence identifies precisely column permutations, with the same representative on both sides of the passage from P to H. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem ParabolicIntersectionMatrices : ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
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
```

Immediate internal dependencies: FoulkesPermutationModule.

Existing repository dependencies: none.

Immediate external dependencies: OwnerOrderedParabolicMatrices, TauImprimitiveWreath, TauColourFibreGroup (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParabolicIntersectionMatrices.json), [proof](FoulkesThreeRow/ParabolicIntersectionMatrices.lean), [compilation evidence](evidence/ParabolicIntersectionMatrices-compile.json).

## UnorderedIntersectionTripleWeights: Multiset description of the monomial coefficients

Main result; compiled and axiom-checked.

### Article

Consequently $M_c(s)$ counts multisets of $b$ triples
\[
 (a-j-k,j,k),\qquad j,k\ge0,\quad j+k\le a,
\]
whose second and third coordinates sum to $s,c$.

[p. 2, §2, orbit description preceding Lemma 2](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article states this endpoint on p. 2 in §2, in the orbit description preceding Lemma 2. The pinned PDF and matching TeX were accessible. The pinned defect ledger contains no finding or missing correction for this endpoint. The article records that the Dörfler–Ikenmeyer–Panova publisher PDF was inaccessible, and the ledger confines the repeated-weight correction to the affected formulas in the inspected preprints. The owner convention in input.request is reflected in the actual induced trivial complex representation for the imprimitive action on Fin b × Fin a and the actual complex Specht characters in the three-variable Frobenius characteristic. The hypotheses a, b ≥ 4 come from §1. Integer weights retain the convention that a negative exponent gives coefficient zero. The triples have three nonnegative coordinates summing to a, so the second and third coordinates j and k determine the first as a − j − k. Sym gives multisets of exactly b triples and counts repeated triples with their multiplicities in the coordinate sums. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem UnorderedIntersectionTripleWeights : ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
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
```

Immediate internal dependencies: ThirdWeightPolynomials, MackeyDoubleCosetMultiplicity, ParabolicIntersectionMatrices.

Existing repository dependencies: none.

Immediate external dependencies: TauOrderedColourPowerSum, TauColourCosetCharacter, TauPermCharacter, TauCharacterPairingSymmetry, TauFrobeniusCycleAverage, TauNormalizedFDRepPairing, TauExactContentColouring, TauPermutationPreservesFibreCardinality, TauBundledCharacterClassFunction, TauBundledPermutationCharacter (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/UnorderedIntersectionTripleWeights.json), [proof](FoulkesThreeRow/UnorderedIntersectionTripleWeights.lean), [compilation evidence](evidence/UnorderedIntersectionTripleWeights-compile.json).

## LowThirdWeightFormulas: The first three third-weight polynomials

Main result; compiled and axiom-checked.

### Article

The first three third-weight polynomials are
\begin{align*}
 M_0(q)&=P_{b,a},\\
 M_1(q)&=[a]_qP_{b-1,a},\\
 M_2(q)&=[a-1]_qP_{b-1,a}+\begin{bmatrix}a+1\\2\end{bmatrix}_qP_{b-2,a}.
\end{align*}

[p. 2, §2, Lemma 2 (lem:weights), with the §1 and §2 conventions](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 2, §2, Lemma 2 (lem:weights), with the conventions of §§1–2. The pinned PDF, matching TeX, and defect ledger were accessible. The ledger records the repeated-weight error for Dörfler–Ikenmeyer–Panova’s inspected preprints. Xiao’s Lemma 2 already contains the corrected Gaussian term. The article records that the Dörfler–Ikenmeyer–Panova publisher PDF was inaccessible. Following the owner conventions in input.request, the three-variable characteristic uses actual complex Specht characters and the trivial complex representation induced from the wreath subgroup in its imprimitive action on Fin b × Fin a. The integer coefficient indices preserve the negative-exponent zero convention, so the three generating polynomials use the finite sum through N = ab. The q-integer and Gaussian expressions use the rational polynomials from the prerequisite translations, mapped to ℂ[q] for equality with the weight polynomials. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem LowThirdWeightFormulas : ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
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
```

Immediate internal dependencies: UnorderedIntersectionTripleWeights, GaussianRectangleEnumeration, UnorderedCoordinatePairGeneratingFunction.

Existing repository dependencies: none.

Immediate external dependencies: MathlibFinsetSumFiberwiseOfMapsTo (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/LowThirdWeightFormulas.json), [proof](FoulkesThreeRow/LowThirdWeightFormulas.lean), [compilation evidence](evidence/LowThirdWeightFormulas-compile.json).

## UnorderedCoordinatePairGeneratingFunction: Sum generating function of unordered second-coordinate pairs

Main result; compiled and axiom-checked.

### Article

For third weight two, either one triple has third coordinate two, contributing $[a-1]_qP_{b-1,a}$, or two triples have third coordinate one. Their second coordinates are an unordered pair $0\le j_1\le j_2\le a-1$, whose sum generating function is $\begin{bmatrix}a+1\\2\end{bmatrix}_q$. The remaining $b-2$ triples give $P_{b-2,a}$. In particular, a repeated second coordinate contributes $q^{2j}$, not $q^j$.

[p. 2, §2, proof of Lemma 2, third weight two](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 2, §2, third-weight-two paragraph in the proof of Lemma 2, with §1 conventions. The pinned PDF and matching TeX were accessible. The pinned defect ledger records the repeated-weight error in the inspected Dörfler–Ikenmeyer–Panova preprints. The selected article already gives the corrected exponent and requires no further correction. The article records that the publisher PDF was inaccessible. Following the owner convention in input.request, the generating functions are actual polynomials in ℚ[X] and the sums range over finite multisets of triples. A sorted pair represents each unordered pair and includes equal coordinates. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem UnorderedCoordinatePairGeneratingFunction : ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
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
```

Immediate internal dependencies: GaussianRectangleEnumeration, UnorderedIntersectionTripleWeights.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/UnorderedCoordinatePairGeneratingFunction.json), [proof](FoulkesThreeRow/UnorderedCoordinatePairGeneratingFunction.lean), [compilation evidence](evidence/UnorderedCoordinatePairGeneratingFunction-compile.json).

## WeylAlternation: Weyl alternation

Main result; compiled and axiom-checked.

### Article

Under the hypotheses of Theorem 1,
\[
 m_\lambda(a,b)=[q^r](1-q)
 \bigl(M_2(q)-(1+q^{-1})M_1(q)+q^{-1}M_0(q)\bigr).
\]

[p. 2, §2, Lemma 3 (lem:weyl)](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned article, p. 2, §2, Lemma 3 (lem:weyl), supplies the endpoint and inherits the hypotheses of Theorem 1. The pinned defect ledger records no defect or missing correction for Lemma 3. Its repeated-weight correction concerns the individual formulas in the inspected Dörfler–Ikenmeyer–Panova preprints. The article records that their publisher PDF was inaccessible, and the prior-art report records that its search found no matching erratum. The owner convention in input.request specifies the complex dimension of equivariant Hom from the actual Specht module to the actual induced trivial module for the imprimitive wreath action on Fin b × Fin a. The shape is (ab − r − 2, r, 2), with the upper bound written as 2*r + 2 ≤ ab. The three-variable Frobenius characteristic is expressed by its Specht–Schur expansion. The weight definition gives zero for any negative exponent. The finite sum for M_c includes 0 ≤ s ≤ ab, which contains every possible nonzero term. Multiplying the displayed Laurent expression by q and taking the coefficient at r + 1 gives exactly the article’s coefficient at r, using ordinary polynomials over Complex. The full decomposition problem remains open, and worldwide novelty of the partial-family results remains unconfirmed. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf#page=2 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem WeylAlternation : ∀ (a b r : Nat) (_ha : 4 ≤ a) (_hb : 4 ≤ b) (hr : 2 ≤ r)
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
```

Immediate internal dependencies: SixTermWeylExpansion, ThirdWeightPolynomials.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolyCoeffSub, MathlibPolyCoeffShift, MathlibPolyCoeffXPowerShift (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/WeylAlternation.json), [proof](FoulkesThreeRow/WeylAlternation.lean), [compilation evidence](evidence/WeylAlternation-compile.json).

## SixTermWeylExpansion: Six-term Weyl weight expansion

Main result; compiled and axiom-checked.

### Article

In three variables the Schur coefficient is obtained by the Weyl alternant. Its six weight terms are
\[
 M_2(r)-M_2(r-1)-M_1(r+1)+M_1(r-1)
   +M_0(r+1)-M_0(r).
\]
They are the shifts $\lambda+(\sigma(1)-1,\sigma(2)-2,\sigma(3)-3)$, with the sign of $\sigma\in S_3$.

[p. 2, §2, proof of Lemma 3, under the hypotheses of Theorem 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned English article, Positive counts for three-row Foulkes constituents with last part two, p. 2, §2, proof of Lemma 3 under the hypotheses of Theorem 1, states this six-term Weyl expansion. The pinned defect ledger retains the six-term determinant and places the repeated-weight correction in the inspected 2019 and 2020 Dörfler–Ikenmeyer–Panova preprints. The article records their publisher PDF as inaccessible, and the prior-art report found no matching erratum in its search. The owner’s convention in input.request gives the multiplicity as the complex dimension of the equivariant Hom from the actual Specht module of shape (ab − r − 2, r, 2) to the trivial module induced from the imprimitive wreath subgroup acting on Fin b × Fin a. The inequality 2*r + 2 ≤ ab implements the stated upper bound. The integer weight indices retain the zero convention for any negative exponent, and the difference of zero-based Fin 3 indices gives the article’s shift σ(i) − i. The full Foulkes decomposition problem remains open, and worldwide novelty of the article’s partial-family results remains unconfirmed. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem SixTermWeylExpansion : ∀ (a b r : Nat) (_ha : 4 ≤ a) (_hb : 4 ≤ b) (hr : 2 ≤ r)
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
```

Immediate internal dependencies: FoulkesPermutationModule, ThirdWeightPolynomials, ThreeVariableSchurSpecialization.

Existing repository dependencies: none.

Immediate external dependencies: TauFrobeniusCycleAverage, TauCharacterHomPairing, TauCharacterPairingSymmetry, TauSchurBialternant, TauAlternantCoefficients, TauBetaNumbers, MathlibPartitionFromParts, TauSchurPolynomial, TauSchurDiagramRename, TauDiagramSchurBialternant, TauYoungDiagramPartitionRows, TauAlternantLeibniz, MathlibMvPolynomialCoeffMulMonomial (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SixTermWeylExpansion.json), [proof](FoulkesThreeRow/SixTermWeylExpansion.lean), [compilation evidence](evidence/SixTermWeylExpansion-compile.json).

## ThreeVariableSchurSpecialization: Preservation of Schur coefficients in three variables

Main result; compiled and axiom-checked.

### Article

Specialization to three variables preserves coefficients of partitions with at most three parts, since their Schur polynomials remain linearly independent and longer partitions specialize to zero.

[p. 2, §2, end of the proof of Lemma 3](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 2, §2, final sentence of the proof of Lemma 3. The pinned defect report has no finding for this endpoint. In the complex coefficient ring of the Frobenius characteristic, a finite alphabet of size d ≥ max(3, n) represents the stable degree-n Schur expansion. Specialization retains x₁, x₂ and x₃ and sets the remaining variables to zero. The conclusion equates the Schur basis coordinates at every partition with at most three parts. The Foulkes application takes n = ab. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem ThreeVariableSchurSpecialization : ∀ (n d : Nat) (_hThree : 3 ≤ d) (hDegree : n ≤ d)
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
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauSchurPolynomial, TauSchurDiagramSpecialization, TauSchurDiagramRename, TauRestrictedSchurBasis (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ThreeVariableSchurSpecialization.json), [proof](FoulkesThreeRow/ThreeVariableSchurSpecialization.lean), [compilation evidence](evidence/ThreeVariableSchurSpecialization-compile.json).

## GaussianSimplification: Gaussian simplification

Main result; compiled and axiom-checked.

### Article

For $a,b\ge4$,
\[
 M_2-(1+q^{-1})M_1+q^{-1}M_0
   =q^2\begin{bmatrix}b-1\\2\end{bmatrix}_q\begin{bmatrix}a+b-2\\b\end{bmatrix}_q.
\]

[p. 2, §2, Lemma 4 (lem:factor); polynomial and rational-function conventions in its proof on p. 3](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 2, §2, Lemma 4 (lem:factor), with the Gaussian conventions on p. 1 and the weight conventions on p. 2. The pinned PDF, matching TeX, and pinned defect report were accessible. The report has no finding for Lemma 4. Its repeated-weight correction concerns the inspected Dörfler–Ikenmeyer–Panova preprints and is already incorporated in Xiao’s Lemma 2. Xiao records that the Dörfler–Ikenmeyer–Panova publisher PDF was inaccessible. Following the polynomial convention in input.request, the equality is in ℂ[q], with the rational Gaussian polynomials mapped to ℂ[q] and the weight polynomials taken from the Frobenius characteristic of the actual induced complex wreath representation. Multiplying the displayed equality by q gives the stated polynomial equality. The indeterminate is nonzero in the fraction field and the polynomial embedding is injective, so this form is equivalent to the display with q⁻¹. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem GaussianSimplification : ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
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
```

Immediate internal dependencies: GaussianRationalIdentities, LowThirdWeightFormulas.

Existing repository dependencies: none.

Immediate external dependencies: MathlibFractionField, MathlibPolyCoeffShift (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/GaussianSimplification.json), [proof](FoulkesThreeRow/GaussianSimplification.lean), [compilation evidence](evidence/GaussianSimplification-compile.json).

## GaussianRationalIdentities: Rational identities in the Gaussian simplification

Main result; compiled and axiom-checked.

### Article

The identity $[a-1]_q-(1+q^{-1})[a]_q=-q^{-1}[a+1]_q$ reduces the left side to
\[
 q^{-1}(P_{b,a}-[a+1]_qP_{b-1,a})
       +\begin{bmatrix}a+1\\2\end{bmatrix}_qP_{b-2,a}.
\]
Here is an explicit rational calculation verifying the simplification. Put $x=q^a$, $y=q^b$, $B=P_{b-2,a}$. Then
\[
 \frac{P_{b,a}}B=\frac{(q-xy)(1-xy)}{(q-y)(1-y)},
 \qquad \frac{P_{b-1,a}}B=\frac{q-xy}{q-y}.
\]
The bracket
$(1-xy)/(1-y)-(1-qx)/(1-q)$ equals
$-(1-x)(q-y)/((1-y)(1-q))$. After collecting terms, the reduced left side divided by $B$ is
\[
 \frac{1-x}{(1-q)(1-q^2)(1-y)}
 \left(-(1-xy/q)(1-q^2)+(1-qx)(1-y)\right).
\]
The parenthesis is $q^2(1-x/q)(1-y/q^2)$. Substituting $x=q^a,y=q^b$ and the Gaussian products gives the claimed right side. This calculation takes place in $\mathbb Q(q)$; both resulting expressions are the displayed polynomials.

[p. 3, §2, proof of Lemma 4, for the hypotheses and notation of Lemma 4](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 3, §2, proof of Lemma 4, with the hypotheses of Lemma 4 and the Gaussian notation of §1. The equality states the result of the rational calculation with the three Gaussian weight expressions from Lemma 2 substituted. The pinned PDF, matching TeX, and pinned defect ledger were accessible. The ledger has no finding for this endpoint. Its repeated-weight correction for the inspected Dörfler–Ikenmeyer–Panova preprints is already reflected in Xiao’s Lemma 2. Xiao records that their publisher PDF was inaccessible. The owner’s convention in input.request is implemented by using actual q-integer and Gaussian polynomials over ℚ with the same Gaussian polynomial as GaussianRectangleEnumeration and LowThirdWeightFormulas. The equality uses their images in ℚ(q) to interpret q⁻¹, and the right side is the image of the displayed polynomial. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem GaussianRationalIdentities : ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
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
```

Immediate internal dependencies: LowThirdWeightFormulas, GaussianRectangleEnumeration.

Existing repository dependencies: none.

Immediate external dependencies: AxiomMathGaussianPolynomial, MathlibFractionField (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/GaussianRationalIdentities.json), [proof](FoulkesThreeRow/GaussianRationalIdentities.lean), [compilation evidence](evidence/GaussianRationalIdentities-compile.json).

## KohTreeType: KOH-tree labels and child parameters

Main result; compiled and axiom-checked.

### Article

A tree of type $(n,k)$ is a finite rooted tree with ordered children and vertex labels $(\mu,c,d)$, where $c\ge0$, $d\ge1$, $\mu\vdash d$, and the root has $c=n,d=k$. A leaf has $d=1,\mu=(1)$ and leaf label $c$. At a nonleaf, require $d\ge2$ and let $j_1<\cdots<j_t$ be the distinct part sizes in $\mu$. Its ordered children have parameters
\[
 c_i=(c+2)j_i-2\sum_{h=1}^{j_i}\mu'_h,
 \qquad d_i=\#\{\text{parts of }\mu\text{ equal to }j_i\}.
\]
Each child chooses its partition of $d_i$ and follows the same rule; negative $c_i$ is disallowed.

[p. 3, §3, KOH-tree definition, citing Pak–Panova–Swanson [4, Definition 3.2]](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The pinned article defines KOH trees on p. 3, §3, citing Pak–Panova–Swanson, arXiv:2511.02312v3, Definition 3.2. The pinned defect ledger records no defect for this definition. The owner’s input.request confirms the article’s requirements that leaves have d = 1, every nonleaf has d ≥ 2, and children have exactly the specified parameters. The characterization uses Fin-indexed children of a WType for finite ordered rooted trees. The parent’s column heights are computed by counting parts above each zero-based column index. The child width is computed in Int and required to be nonnegative before conversion to Nat. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://arxiv.org/pdf/2511.02312v3#page=6 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem KohTreeType : let Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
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
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/KohTreeType.json), [proof](FoulkesThreeRow/KohTreeType.lean), [compilation evidence](evidence/KohTreeType-compile.json).

## KohTreeExpansion: KOH-tree expansion with finite sums and integral nonnegative shifts

Main result; compiled and axiom-checked.

### Article

For the multiset of leaf labels $L(T)$ one has
\[
 \begin{bmatrix}n+k\\k\end{bmatrix}_q
 =\sum_T q^{(nk-\sum_{d\in L(T)}d)/2}
                \prod_{d\in L(T)}[d+1]_q.
\]
The cited expansion includes finiteness, integrality and nonnegativity of these shifts.

[p. 3, §3, following the KOH-tree definition, citing Pak–Panova–Swanson [4, Proposition 3.4]](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 3, §3, citing Pak–Panova–Swanson, arXiv:2511.02312v3, Definition 3.2 and Proposition 3.4. The pinned defect ledger has no entry for this expansion. The selected article uses the root conventions n ≥ 0 and k ≥ 1. The cited Proposition 3.4 states n, k ≥ 1. The owner’s input.request confirms the article’s d = 1 leaf rule, d ≥ 2 nonleaf rule, and exact ordered child parameters. The statement gives an exact finite enumeration and makes each shift a nonnegative integer by requiring a natural number whose double plus the sum of the leaf labels is n·k. The identity is in ℚ[X], using the Gaussian polynomial convention of GaussianRectangleEnumeration and the ordered tree rule of KohTreeType. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://arxiv.org/pdf/2511.02312v3#page=6 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem KohTreeExpansion : let Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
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
```

Immediate internal dependencies: KohTreeType, GaussianRectangleEnumeration.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/KohTreeExpansion.json), [proof](FoulkesThreeRow/KohTreeExpansion.lean), [compilation evidence](evidence/KohTreeExpansion-compile.json).

## MarkedKohTreePairs: Definition of the marked KOH-tree pairs

Main result; compiled and axiom-checked.

### Article

For $a,b,r$ as in Theorem 1, define $\mathcal C(a,b,r)$ as follows. Choose two KOH trees of types $(b-3,2)$ and $(a-2,b)$. List all their leaves in depth-first order, taking the first tree first, with labels $d_1,\ldots,d_\ell$. Set
\[
 D=ab-6,\qquad \delta=\frac{D-\sum_i d_i}{2},\qquad t=r-2.
\]
Attach integer marks satisfying
\[
 0=k_1\le k_2\le\cdots\le k_\ell=t-\delta,
 \qquad
 k_{i+1}-k_i\le
 \min\left(\sum_{j\le i}d_j-2k_i,d_{i+1}\right)
 \quad(i<\ell).
\]
There are no admissible marks if the conditions cannot hold. This defines the objects using finite trees and explicit integer inequalities, without a rank or coefficient test.

[p. 3, §3, definition of the counted objects immediately before Theorem 5](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 3, §3, definition immediately before Theorem 5, with the parameter bounds from Theorem 1. The pinned defect report has no entry for this definition. The owner’s input.request calls for actual finite objects, the exact ordered child rule with d = 1 at leaves and d ≥ 2 at nonleaves, and derivation of the shift parity and nonnegativity. The tree rule matches KohTreeType and KohTreeExpansion. Concatenating the ordered child traversals gives depth-first leaf order, and the first tree’s leaves precede the second tree’s. Exact Finset membership specifies every marked pair, including an empty enumeration when the conditions cannot hold. The local Nat shift is uniquely specified by 2·shift + sum of the leaf labels = ab − 6. Its existence for valid tree pairs follows from the shifts in KohTreeExpansion since 2(b − 3) + b(a − 2) = ab − 6. Mark values, the target t − shift and the adjacent bounds are in Int. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem MarkedKohTreePairs : let Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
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
```

Immediate internal dependencies: KohTreeType, KohTreeExpansion.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/MarkedKohTreePairs.json), [proof](FoulkesThreeRow/MarkedKohTreePairs.lean), [compilation evidence](evidence/MarkedKohTreePairs-compile.json).

## PositiveCountingRule: Positive counting rule

Main result; compiled and axiom-checked.

### Article

For $a,b\ge4$ and $2\le r\le\lfloor(ab-2)/2\rfloor$,
\[
 m_{(ab-r-2,r,2)}(a,b)=|\mathcal C(a,b,r)|.
\]

[p. 4, §3, Theorem 5 (thm:positive); counted objects defined on p. 3](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned article, p. 4, §3, Theorem 5 (thm:positive), states the equality. The counted objects are defined on p. 3 and the multiplicity convention on p. 1. The pinned TeX matches the owner’s SHA256 and the pinned defect ledger has no entry for Theorem 5. The article incorporates the known correction to the inspected Dörfler–Ikenmeyer–Panova preprints and records that their publisher PDF was inaccessible. The owner’s input.request specifies natural-number bounds with 2*r + 2 ≤ a*b and the dimension of equivariant Hom from the actual complex Specht module of shape (ab − r − 2, r, 2) to the induced trivial representation of the imprimitive wreath subgroup on Fin b × Fin a. The exact Finset membership condition uses the repaired article’s ordered children, d = 1 at leaves, d ≥ 2 at nonleaves, and depth-first leaf order with the first tree first. The natural shift is uniquely specified by 2·shift + sum of the leaf labels = ab − 6, with integrality and nonnegativity derived from the tree rules. The cardinality counts every admissible ordered pair of trees with its integer marks. The general decomposition problem remains open and worldwide novelty for this family remains unconfirmed. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf#page=4 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem PositiveCountingRule : let Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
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
```

Immediate internal dependencies: GaussianProductMultiplicity, KohTreeExpansion, MarkedKohTreePairs, QIntegerProductMarkingIdentity.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolyCoeffShift, MathlibPolyCoeffXPowerShift, MathlibFinsetCardFiberwise, MathlibPolyCoeffMap (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/PositiveCountingRule.json), [proof](FoulkesThreeRow/PositiveCountingRule.lean), [compilation evidence](evidence/PositiveCountingRule-compile.json).

## QIntegerProductMarkingIdentity: First-difference coefficients count the admissible markings

Main result; compiled and axiom-checked.

### Article

A pair of trees contributes $q^\delta\prod_i[d_i+1]_q$. Its center is $D/2$, since $2\delta+\sum_i d_i=D$. If $t-\delta<0$ it contributes zero. Otherwise $t\le D/2$ gives $t-\delta\le(\sum_i d_i)/2$. The product-of-$q$-integers difference identity [4, Lemma 4.2] says that the coefficient of $q^{t-\delta}$ in $(1-q)\prod_i[d_i+1]_q$ is exactly the number of the displayed markings.

[p. 4, §3, proof of Theorem 5, using the marks on p. 3 and Pak–Panova–Swanson [4, Lemma 4.2]](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 4, §3, proof of Theorem 5, with the tree and marking rules on p. 3 and the parameter bounds from Theorem 1. The cited result is Pak–Panova–Swanson, arXiv:2511.02312v3, p. 9, Lemma 4.2, applied to the concatenated depth-first leaf labels. The pinned defect ledger has no entry for this endpoint. The owner’s input.request confirms the repaired article’s leaf and nonleaf rules, exact child parameters, finite objects, and the requirement to derive shift integrality and nonnegativity. The natural shift is therefore a conclusion, and its defining equation determines it uniquely. The two valid tree types and 2r + 2 ≤ ab give the first-half range whenever t − shift is nonnegative. The signed coefficient is zero at a negative index, and the Finset contains exactly the admissible integer markings. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://arxiv.org/pdf/2511.02312v3#page=9 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem QIntegerProductMarkingIdentity : let Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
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
```

Immediate internal dependencies: MarkedKohTreePairs, QIntegerProductDecomposition, KohTreeExpansion.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolyCoeffSub, MathlibPolyCoeffShift, MathlibGeomSumMulNeg (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/QIntegerProductMarkingIdentity.json), [proof](FoulkesThreeRow/QIntegerProductMarkingIdentity.lean), [compilation evidence](evidence/QIntegerProductMarkingIdentity-compile.json).

## BlockSizeFourPairCount: Elementary two-integer rule for blocks of size four

Main result; compiled and axiom-checked.

### Article

Let $b\ge4$ and $2\le r\le2b-1$. Then $m_{(4b-r-2,r,2)}(4,b)$ is the number of pairs $(j,k)\in\mathbb Z_{\ge0}^2$ satisfying
\[
 2j\le b-3,\qquad 2k\le b,\qquad
 0\le r-2-2j-2k\le\min(2b-6-4j,2b-4k).
\]

[p. 4, §4, Corollary 6 (cor:four)](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s pinned Positive counts for three-row Foulkes constituents with last part two, p. 4, §4, Corollary 6 (cor:four), supplies the statement. The PDF, matching TeX and pinned defect ledger were accessible. The ledger records no defect or missing correction for this corollary. The article reports that the Dörfler–Ikenmeyer–Panova publisher PDF was inaccessible and incorporates the inspected preprint’s repeated-weight correction in Lemma 2. The owner’s input.request specifies the complex dimension of the equivariant Hom from the actual complex Specht module of shape (4b − r − 2, r, 2) to the actual induced trivial module for the imprimitive wreath subgroup acting on Fin b × Fin 4. The finite ranges encode 2j ≤ b − 3 and 2k ≤ b. The residual and its upper bound use integer subtraction. The general uniform positive decomposition problem remains open, and the worldwide novelty of this partial family remains unconfirmed. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf#page=4 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem BlockSizeFourPairCount : ∀ (b r : Nat) (hb : 4 ≤ b) (hr : 2 ≤ r) (hupper : r ≤ 2 * b - 1),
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
```

Immediate internal dependencies: GaussianProductMultiplicity, TwoRowRectangleChainDecomposition, QIntegerProductDecomposition, GaussianRectangleEnumeration.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolyCoeffSub, MathlibPolyCoeffShift, MathlibFractionField, MathlibGeomSumMulNeg (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BlockSizeFourPairCount.json), [proof](FoulkesThreeRow/BlockSizeFourPairCount.lean), [compilation evidence](evidence/BlockSizeFourPairCount-compile.json).

## TwoRowRectangleChainDecomposition: Chain decomposition and Gaussian enumeration of a two-row rectangle

Main result; compiled and axiom-checked.

### Article

For $c\ge0$, partitions $(x,y)$ with $0\le y\le x\le c$ split into chains indexed by $0\le j\le\lfloor c/2\rfloor$. The chain starts at $(j,j)$, follows $(x,j)$ to $(c-j,j)$ and then follows $(c-j,y)$ to $(c-j,c-j)$. A pair belongs to chain $j=\min(y,c-x)$, proving disjointness and coverage. Its rank generating function is $q^{2j}[2c-4j+1]_q$. Thus
\[
 \begin{bmatrix}c+2\\2\end{bmatrix}_q=\sum_{j=0}^{\lfloor c/2\rfloor}q^{2j}[2c-4j+1]_q.
\]

[p. 4, §4, proof of Corollary 6](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 4, §4, first paragraph of the proof of Corollary 6. The pinned defect ledger has no finding for this endpoint. The owner’s polynomial convention is implemented in ℚ[X] with the Gaussian recurrence from GaussianRectangleEnumeration. The two intervals describe the coordinatewise chain and include their common corner once. The membership equivalence records coverage and the unique index min(y, c − x). https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem TwoRowRectangleChainDecomposition : let qInteger : Nat → Polynomial Rat :=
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
```

Immediate internal dependencies: GaussianRectangleEnumeration.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TwoRowRectangleChainDecomposition.json), [proof](FoulkesThreeRow/TwoRowRectangleChainDecomposition.lean), [compilation evidence](evidence/TwoRowRectangleChainDecomposition-compile.json).

## QIntegerProductDecomposition: Product of two q-integers

Main result; compiled and axiom-checked.

### Article

The elementary identity
\[
 [L+1]_q[M+1]_q
 =\sum_{i=0}^{\min(L,M)}q^i[L+M-2i+1]_q
\]
follows by counting each coefficient on both sides.

[p. 4, §4, elementary identity in the proof of Corollary 6](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, p. 4, §4, the displayed q-integer product identity in the proof of Corollary 6. The pinned defect report lists no defect for this identity. The local geometric sum follows the article’s §1 convention in ℚ[X], as requested. The interval includes both endpoints and ensures 2i ≤ L + M, so natural subtraction preserves the displayed index. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem QIntegerProductDecomposition : let qInteger : Nat → Polynomial Rat :=
  fun s => Finset.sum (Finset.range s) (fun j => (Polynomial.X : Polynomial Rat) ^ j)
∀ L M : Nat,
  qInteger (L + 1) * qInteger (M + 1) =
    Finset.sum (Finset.Icc 0 (Nat.min L M))
      (fun i => (Polynomial.X : Polynomial Rat) ^ i * qInteger (L + M - 2 * i + 1))
```

Immediate internal dependencies: GaussianRectangleEnumeration.

Existing repository dependencies: none.

Immediate external dependencies: MathlibGeomSumMulNeg (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/QIntegerProductDecomposition.json), [proof](FoulkesThreeRow/QIntegerProductDecomposition.lean), [compilation evidence](evidence/QIntegerProductDecomposition-compile.json).

## RepeatedThirdWeightCorrection: Correction for a repeated third-weight-one monomial

Main result; compiled and axiom-checked.

### Article

The inspected 2020 NSF copy of [3], Proposition 4.5 on PDF p. 10, counts a repeated third-weight-one monomial using $[a]_q$; its second-coordinate contribution is $\sum_{j=0}^{a-1}q^{2j}=[a]_{q^2}$. The propagated individual formula in Proposition 4.8, PDF p. 12, differs accordingly.

[p. 4, §5, source correction to the inspected NSF preprint [3], Propositions 4.5 and 4.8 on that PDF's pp. 10 and 12](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 4, §5, opening paragraph, with the conventions and weight and multiplicity formulas in §§1–2. The pinned PDF, matching TeX, and defect ledger were accessible. The ledger confirms the defect in Dörfler–Ikenmeyer–Panova, On geometric complexity theory: Multiplicity obstructions are stronger than occurrence obstructions, 18 March 2020 NSF preprint, Proposition 4.5 on PDF p. 10 and the propagated individual formula in Proposition 4.8 on PDF p. 12. Xiao’s article already states the correction. The inspected preprint’s Proposition 4.8 is represented by its equivalent polynomial expression in the proof on p. 12, with the coefficient taken in degree r + 1. The publisher PDF was inaccessible according to the pinned records, and their bounded search found no matching erratum. The attribution is to the inspected NSF preprint. The owner clarification in input.request specifies the corrected English endpoint, actual polynomials and the dimension of the equivariant Hom from the complex Specht module to the trivial complex module induced from the imprimitive wreath subgroup. This is a partial family of the general Foulkes decomposition problem, which remains open. Worldwide novelty remains unconfirmed. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json https://par.nsf.gov/servlets/purl/10173796 [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem RepeatedThirdWeightCorrection : ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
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
```

Immediate internal dependencies: UnorderedCoordinatePairGeneratingFunction, LowThirdWeightFormulas, SixTermWeylExpansion, GaussianRectangleEnumeration, WeylAlternation.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolyCoeffShift (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RepeatedThirdWeightCorrection.json), [proof](FoulkesThreeRow/RepeatedThirdWeightCorrection.lean), [compilation evidence](evidence/RepeatedThirdWeightCorrection-compile.json).

## RepeatedWeightCounterexample: Multiplicity at a = b = 4 and shape (11,3,2)

Main result; compiled and axiom-checked.

### Article

At $a=b=4$, $\lambda=(11,3,2)$, direct multiset enumeration gives the six Weyl terms $14,10,9,5,4,3$ and hence
\[
 m_{(11,3,2)}(4,4)=14-10-9+5+4-3=1,
\]
whereas that printed formula gives $3$. The correction in Lemma 2 gives $1$.

[p. 4, §5, numerical discrepancy with the inspected NSF preprint [3]](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 4, §5, with the weight convention and corrected formula in §2, Lemma 2. The pinned article PDF and matching TeX and the defect report were accessible. The report confirms the repeated-weight error in the inspected Dörfler–Ikenmeyer–Panova NSF preprint dated 18 March 2020, Proposition 4.5 on PDF p. 10 and the resulting individual formula in Proposition 4.8 on PDF p. 12. Xiao’s endpoint already states the correction. The six numerical terms are in the determinant order of Proposition 4.8, so the two negative terms and the two positive terms within the list appear in the opposite order to their counterparts in the article’s §2 expansion. The printed polynomial uses the displayed Proposition 4.8 formula with (1 − q⁴)/(1 − q²) written as 1 + q². Both individual formulas use degree 4, corresponding to r + 1 at r = 3. The prior-art record reports that the publisher PDF was inaccessible and that its search found no matching erratum. The owner convention in input.request specifies multiplicity as the complex dimension of the equivariant Hom from the actual complex Specht module to the trivial representation induced from the imprimitive wreath subgroup. The general Foulkes decomposition problem remains open, and worldwide novelty of the partial family remains unconfirmed. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json https://par.nsf.gov/servlets/purl/10173796 [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem RepeatedWeightCounterexample : let a : Nat := 4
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
```

Immediate internal dependencies: RepeatedThirdWeightCorrection, LowThirdWeightFormulas, SixTermWeylExpansion, UnorderedIntersectionTripleWeights.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolyCoeffXPowerShift (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RepeatedWeightCounterexample.json), [proof](FoulkesThreeRow/RepeatedWeightCounterexample.lean), [compilation evidence](evidence/RepeatedWeightCounterexample-compile.json).

## SwapDifferenceCancellation: Cancellation of the repeated-weight error in the swap difference

Main result; compiled and axiom-checked.

### Article

Attribution is to the inspected preprint version; the publisher PDF was inaccessible. The error is symmetric in $a,b$ and cancels in their swap difference, so this computation does not refute their comparison proposition or its corollary.

[p. 4, §5, limits of the correction to the inspected preprint](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 4, §5, last sentence of the source-correction paragraph, with the parameters and partition convention of §1. The pinned PDF, matching TeX and pinned defect ledger were accessible. The ledger confirms the repeated-weight defect in the inspected 18 March 2020 NSF preprint by Dörfler, Ikenmeyer and Panova, Proposition 4.5 on PDF p. 10 and the propagated individual formula in Proposition 4.8 on PDF p. 12. It records cancellation for the comparison in Proposition 4.9 and Corollary 4.10. The pinned ledger's secondary factored expression drops a factor of (1 − q). Its unfactored error retains that factor and matches the polynomial used here. The printed individual coefficient is expressed in the equivalent polynomial form displayed on the same page as Proposition 4.8, in degree r + 1. The article records that the publisher PDF was inaccessible, and the pinned sources supply no publisher-version correction. Attribution is confined to the inspected NSF preprint. The owner conventions in input.request are applied using actual rational polynomials and, in both orders of the parameters, the dimension of the equivariant Hom from the complex Specht module to the trivial complex module induced from the imprimitive wreath subgroup. The equality concerns the last-part-two family. The full decomposition problem remains open and novelty remains unconfirmed. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json https://par.nsf.gov/servlets/purl/10173796#page=12 [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem SwapDifferenceCancellation : ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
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
```

Immediate internal dependencies: RepeatedThirdWeightCorrection, GaussianRectangleEnumeration.

Existing repository dependencies: none.

Immediate external dependencies: AxiomMathGaussianPolynomial, MathlibFractionField, MathlibGeomSumMulNeg (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SwapDifferenceCancellation.json), [proof](FoulkesThreeRow/SwapDifferenceCancellation.lean), [compilation evidence](evidence/SwapDifferenceCancellation-compile.json).

## ComplexSpechtModule: Complex polytabloid Specht module

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $n\ge 0$, let $\lambda\vdash n$, and let $t$ be a $\lambda$-tableau
([[def-partition-young-diagram-and-conjugate-partition]],
[[def-young-tableau-standard-tableau-and-shape]]). Use the left action of
$S_n$ on tableaux, tabloids, and $M^\lambda$
([[def-young-subgroup-tabloid-and-permutation-module]]). For each
$\gamma\in C_t$, let $\operatorname{sgn}(\gamma)$ be its inversion sign in
$S_n$. The order-preserving relabelling
$\iota_n:\{1,\ldots,n\}\to\{0,\ldots,n-1\}$, $i\mapsto i-1$, carries each
inversion pair $(i,j)$ bijectively to $(i-1,j-1)$; thus this sign is exactly
the published inversion sign on the finite ordinal
([[def-inversions-inversion-number-and-sign]]). For $n=0$, both groups are
trivial and the sign is $1$.

The **column antisymmetrizer**, **polytabloid**, and **Specht space** are
$$\kappa_t:=\sum_{\gamma\in C_t}\operatorname{sgn}(\gamma)\gamma\quad\in\mathbb C[S_n],\qquad e_t:=\kappa_t\cdot\{t\}\quad\in M^\lambda,\qquad S^\lambda:=\operatorname{span}_{\mathbb C}\{e_s:s\text{ is a }\lambda\text{-tableau}\}.$$
The elements of the sum are in the finite subgroup $C_t$, and each acts by the
declared left action on the tabloid basis, so these are well-defined finite
expressions.

For every tableau, $C_t\cap R_t=\{1\}$: a permutation in both stabilizers
preserves the row and column of each entry, and each row-column intersection
contains at most one node. Thus $\gamma\{t\}$ are distinct as $\gamma$ ranges
over $C_t$, and the coefficient of $\{t\}$ in $e_t$ is $1$. In particular,
$e_t\ne0$. When $n=0$, the empty tableau has $C_t=\{1\}$, so
$\kappa_t=1$, $e_t=\{\varnothing\}$, and $S^\varnothing=\mathbb C$.

[Alphabeta Math Library, Definition](https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/def-column-antisymmetrizer-polytabloid-and-specht-module.md#L33-L57)

### Lean statement

Translation source: portal. The plan selects the Alphabeta Math Library definition of the column antisymmetrizer, polytabloid and Specht module. Section 1 of the pinned English article supplies the Foulkes context. The owner clarifies in input.request that the multiplicity is the complex dimension of the equivariant Hom from the actual Specht representation to the Foulkes module. The returned representation is therefore the concrete complex polytabloid span with the induced left action. The pinned literature defect ledger records no finding about this definition. Its repeated-weight finding concerns individual formulas in the inspected Dörfler–Ikenmeyer–Panova preprints. Section 5 of the English article records that the publisher PDF was inaccessible. The definition elaborated against the pinned compiled modules, and its axiom audit returned propext, Classical.choice and Quot.sound. https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/def-column-antisymmetrizer-polytabloid-and-specht-module.md#L33-L57 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
def ComplexSpechtModule : (n : Nat) → (shape : Nat.Partition n) →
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
      Nonempty (S.toSubmodule ≃ₗ[Complex] Complex)) } := fun n shape => by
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
        (LinearEquiv.coord Complex M.V (e t₀) (eNonzero t₀))⟩
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauComplexSpecht, TauConcreteSpechtSpan, TauPolytabloidFormula, TauColumnAntisymmetrizer, TauRowColumnIntersection, TauPermutationBaseChange, MathlibTensorInjective, MathlibSignByOrderedPairs, TauTableauRelabelling, MathlibSignTransport (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ComplexSpechtModule.json), [proof](FoulkesThreeRow/ComplexSpechtModule.lean), [compilation evidence](evidence/ComplexSpechtModule-compile.json).

## TrivialInductionCosetPermutation: Induction of the trivial module on left cosets

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $G$ be a finite group and let $H\le G$. Inducing the trivial complex
representation of $H$ to $G$ gives the permutation representation of $G$ on the
left coset set $G/H$.

[Alphabeta Math Library, Statement](https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/thm-induction-of-the-trivial-representation-is-the-permutation-representation-on-left-cosets.md#L29-L31)

### Lean statement

Translation source: portal. The plan selects the Alphabeta Math Library statement at lines 29–31 because this endpoint has no article statement. The owner’s clarification in input.request calls for actual complex representations. The translation states an equivariant isomorphism between induction of the one-dimensional trivial module and the permutation module on left cosets gH, with G acting by left multiplication. For finite G, the induced module realizes the portal’s covariant-function convention up to equivariant isomorphism. The pinned defect report has no finding for this endpoint. Its repeated-weight correction concerns formulas in the inspected Dörfler–Ikenmeyer–Panova preprints. The English article records that the publisher PDF was inaccessible. https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/thm-induction-of-the-trivial-representation-is-the-permutation-representation-on-left-cosets.md#L29-L31 [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem TrivialInductionCosetPermutation : ∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
  Nonempty (CategoryTheory.Iso
    (TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex)))
    (FDRep.ofShrink (Representation.ofMulAction Complex G (HasQuotient.Quotient G H))))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauTrivialInduction, TauFiniteInduction, TauFDRepOfShrinkEquiv, TauLinearEquivToFDRepIso (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TrivialInductionCosetPermutation.json), [proof](FoulkesThreeRow/TrivialInductionCosetPermutation.lean), [compilation evidence](evidence/TrivialInductionCosetPermutation-compile.json).

## ComplexCharacterFrobeniusReciprocity: Frobenius reciprocity for complex characters

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $G$ be a finite group, let $H\le G$, let $\chi$ be a complex character of
$H$, and let $\psi$ be a complex character of $G$. Then

$$\langle \operatorname{Ind}_H^G\chi,\psi\rangle_G = \langle \chi,\operatorname{Res}_H^G\psi\rangle_H.$$

[Alphabeta Math Library, Statement](https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/cor-frobenius-reciprocity-for-complex-characters.md#L28-L31)

### Lean statement

Translation source: portal. The selected item supplies its statement in the Alphabeta Math Library. W and V range over the finite-dimensional complex representations affording the two characters. On these characters, FDRep.conj_char identifies TauCeti’s inversion-based pairing with the portal’s normalized Hermitian pairing, with conjugation in the second argument. The owner clarifies that characterPairing_ofFDRep_eq_finrank returns Hom(second, first), so pairing symmetry is needed when using it to compute Hom(first, second). This convention leaves the portal equality intact. The pinned defect report was read and has no finding for this endpoint. [Alphabeta Math Library, cor-frobenius-reciprocity-for-complex-characters, Statement](https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/cor-frobenius-reciprocity-for-complex-characters.md#L28-L31) [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem ComplexCharacterFrobeniusReciprocity : ∀ (G : Type*) [Group G] [Fintype G] (H : Subgroup G),
  letI : Fintype H := Fintype.ofFinite H
  ∀ (W : FDRep Complex H) (V : FDRep Complex G),
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep W))
        (TauCeti.ClassFunction.ofFDRep V) =
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep W)
        (TauCeti.ClassFunction.ofFDRep (Subgroup.resFDRep H V))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauFrobeniusReciprocity, TauCharacterHomPairing, TauCharacterPairingSymmetry (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ComplexCharacterFrobeniusReciprocity.json), [proof](FoulkesThreeRow/ComplexCharacterFrobeniusReciprocity.lean), [compilation evidence](evidence/ComplexCharacterFrobeniusReciprocity-compile.json).
