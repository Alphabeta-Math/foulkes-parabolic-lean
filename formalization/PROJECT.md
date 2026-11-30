# Project

## FoulkesPermutationModule: Foulkes permutation module and Specht multiplicity

Main result; pending.

### Article

Let $a,b\ge4$ be integers, $N=ab$, and let $F_b^a$ be the complex permutation module of $S_N$ on unordered partitions into $b$ blocks of size $a$. Thus
$F_b^a=\operatorname{Ind}_{S_a\wr S_b}^{S_N}\mathbf1$.
For a partition $\lambda$ of $N$, write $m_\lambda(a,b)$ for the multiplicity of the complex Specht module $S^\lambda$ in $F_b^a$.

[p. 1, §1, opening paragraph](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: ComplexSpechtModule, TrivialInductionCosetPermutation.

Existing repository dependencies: none.

Immediate external dependencies: TauImprimitiveWreath, MathlibOrbitStabilizer (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/FoulkesPermutationModule.lean), [compilation evidence](evidence/FoulkesPermutationModule-compile.json).

## GaussianRectangleEnumeration: Gaussian polynomial and rectangle enumeration

Main result; pending.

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

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 1, §1, conventions before Theorem 1. The pinned defect ledger has no finding for this endpoint. The owner’s polynomial convention is implemented in ℚ[X], with its fraction field used for the displayed quotient product. The polynomial uses the planned AxiomMath q-Pascal recurrence over ℤ, mapped to ℚ. The local q-integer binding records the geometric-sum convention. The coefficient at n of P_{b,a} counts partitions of n with at most b parts and each part at most a. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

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
let P : Nat → Nat → Polynomial Rat := fun b a => gaussian (a + b) b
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

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: WeylAlternation, GaussianSimplification.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolyCoeffShift (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/GaussianProductMultiplicity.lean), [compilation evidence](evidence/GaussianProductMultiplicity-compile.json).

## FoulkesFrobeniusCharacteristic: Frobenius characteristic of the Foulkes module

Main result; pending.

### Article

The Frobenius characteristic of $F_b^a$ is $h_b[h_a]$.

[p. 2, §2, opening paragraph](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: FoulkesPermutationModule, FrobeniusCharacteristicMap, CompleteHomogeneousPowerSumExpansion.

Existing repository dependencies: none.

Immediate external dependencies: TauPermCharacter, TauImprimitiveWreath (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/FoulkesFrobeniusCharacteristic.lean), [compilation evidence](evidence/FoulkesFrobeniusCharacteristic-compile.json).

## ThirdWeightPolynomials: Monomial coefficients and third-weight generating polynomials

Main result; pending.

### Article

The Frobenius characteristic of $F_b^a$ is $h_b[h_a]$. In three variables, let $M_c(s)$ be the coefficient of $x_1^{N-s-c}x_2^s x_3^c$, with a negative exponent giving zero, and set $M_c(q)=\sum_s M_c(s)q^s$.

[p. 2, §2, opening paragraph](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: FoulkesFrobeniusCharacteristic, FrobeniusCharacteristicMap.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/ThirdWeightPolynomials.lean), [compilation evidence](evidence/ThirdWeightPolynomials-compile.json).

## MackeyDoubleCosetMultiplicity: Permutation character multiplicity as a double-coset count

Main result; pending.

### Article

Fix a partition of the letters into three color classes and let $K$ be its Young subgroup. The multiplicity of its permutation character against $F_b^a$ is the number of double cosets $K\backslash S_N/(S_a\wr S_b)$, by finite-group Mackey theory and Frobenius reciprocity.

[p. 2, §2, orbit description preceding Lemma 2](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: FoulkesPermutationModule, ComplexCharacterFrobeniusReciprocity, MackeyRestrictionFormula.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/MackeyDoubleCosetMultiplicity.lean), [compilation evidence](evidence/MackeyDoubleCosetMultiplicity-compile.json).

## ParabolicIntersectionMatrices: Intersection matrices and forgetting column order

Main result; pending.

### Article

Start with the ordered parabolic base $P=S_a^b$. Its double cosets are nonnegative intersection matrices with prescribed row and column sums. Passing to $P\rtimes S_b$ forgets column order.

[p. 2, §2, orbit description preceding Lemma 2](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: FoulkesPermutationModule.

Existing repository dependencies: none.

Immediate external dependencies: OwnerOrderedParabolicMatrices, TauImprimitiveWreath, TauColourFibreGroup (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/ParabolicIntersectionMatrices.lean), [compilation evidence](evidence/ParabolicIntersectionMatrices-compile.json).

## UnorderedIntersectionTripleWeights: Multiset description of the monomial coefficients

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: ThirdWeightPolynomials, MackeyDoubleCosetMultiplicity, ParabolicIntersectionMatrices.

Existing repository dependencies: none.

Immediate external dependencies: TauOrderedColourPowerSum, TauColourCosetCharacter, TauPermCharacter (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/UnorderedIntersectionTripleWeights.lean), [compilation evidence](evidence/UnorderedIntersectionTripleWeights-compile.json).

## LowThirdWeightFormulas: The first three third-weight polynomials

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: ThirdWeightPolynomials, UnorderedIntersectionTripleWeights, GaussianRectangleEnumeration, UnorderedCoordinatePairGeneratingFunction.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/LowThirdWeightFormulas.lean), [compilation evidence](evidence/LowThirdWeightFormulas-compile.json).

## UnorderedCoordinatePairGeneratingFunction: Sum generating function of unordered second-coordinate pairs

Main result; pending.

### Article

For third weight two, either one triple has third coordinate two, contributing $[a-1]_qP_{b-1,a}$, or two triples have third coordinate one. Their second coordinates are an unordered pair $0\le j_1\le j_2\le a-1$, whose sum generating function is $\begin{bmatrix}a+1\\2\end{bmatrix}_q$. The remaining $b-2$ triples give $P_{b-2,a}$. In particular, a repeated second coordinate contributes $q^{2j}$, not $q^j$.

[p. 2, §2, proof of Lemma 2, third weight two](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: GaussianRectangleEnumeration, UnorderedIntersectionTripleWeights.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/UnorderedCoordinatePairGeneratingFunction.lean), [compilation evidence](evidence/UnorderedCoordinatePairGeneratingFunction-compile.json).

## WeylAlternation: Weyl alternation

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: SixTermWeylExpansion.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolyCoeffSub, MathlibPolyCoeffShift (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/WeylAlternation.lean), [compilation evidence](evidence/WeylAlternation-compile.json).

## SixTermWeylExpansion: Six-term Weyl weight expansion

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: FoulkesPermutationModule, ThirdWeightPolynomials, ThreeVariableSchurSpecialization.

Existing repository dependencies: none.

Immediate external dependencies: TauFrobeniusCycleAverage, TauCharacterHomPairing, TauCharacterPairingSymmetry, TauAlternantCoefficients, TauBetaNumbers, MathlibPartitionFromParts (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/SixTermWeylExpansion.lean), [compilation evidence](evidence/SixTermWeylExpansion-compile.json).

## ThreeVariableSchurSpecialization: Preservation of Schur coefficients in three variables

Main result; pending.

### Article

Specialization to three variables preserves coefficients of partitions with at most three parts, since their Schur polynomials remain linearly independent and longer partitions specialize to zero.

[p. 2, §2, end of the proof of Lemma 3](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: StableSchurBialternant.

Existing repository dependencies: none.

Immediate external dependencies: TauSchurPolynomial, TauSchurBialternant, TauAlternantCoefficients, TauBetaNumbers (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/ThreeVariableSchurSpecialization.lean), [compilation evidence](evidence/ThreeVariableSchurSpecialization-compile.json).

## GaussianSimplification: Gaussian simplification

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: GaussianRationalIdentities, LowThirdWeightFormulas.

Existing repository dependencies: none.

Immediate external dependencies: MathlibFractionField (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/GaussianSimplification.lean), [compilation evidence](evidence/GaussianSimplification-compile.json).

## GaussianRationalIdentities: Rational identities in the Gaussian simplification

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: LowThirdWeightFormulas, GaussianRectangleEnumeration.

Existing repository dependencies: none.

Immediate external dependencies: AxiomMathGaussianPolynomial, MathlibFractionField (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/GaussianRationalIdentities.lean), [compilation evidence](evidence/GaussianRationalIdentities-compile.json).

## KohTreeType: KOH-tree labels and child parameters

Main result; pending.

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

Translation source: article. The pinned article, p. 3, §3, defines this endpoint and credits Pak–Panova–Swanson, arXiv:2511.02312v3, Definition 3.2. The pinned defect ledger records no defect for this definition. The owner’s explicit convention that every nonleaf has d ≥ 2 and every leaf has d = 1 matches the pinned article. Fin-indexed children of a WType encode finite ordered trees. The column sum counts parts above each zero-based column index, and the signed width formula has an explicit nonnegativity guard before conversion to Nat. The characterization compiled with the pinned Lean toolchain and the standard axioms propext, Classical.choice, and Quot.sound. [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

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

Main result; pending.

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

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 3, §3, following the KOH-tree definition and citing Pak–Panova–Swanson, arXiv:2511.02312v3, Proposition 3.4. The pinned defect ledger records no finding for this endpoint. The article states the expansion with its root conventions n ≥ 0 and k ≥ 1. The cited proposition explicitly assumes n,k ≥ 1. The owner’s input.request confirms the article’s requirement that every nonleaf has d ≥ 2, every leaf has d = 1, and the child parameters obey the stated rule. A signed nonnegativity guard enforces the article’s restriction on child widths. The exact finite enumeration and the equation 2·shift + sum of leaf labels = n·k make finiteness and nonnegative integral shifts conclusions. The polynomial lives in ℚ[X]. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://arxiv.org/pdf/2511.02312v3#page=6 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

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
∀ (n k : Nat), 1 ≤ k →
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

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: KohTreeType, KohTreeExpansion.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/MarkedKohTreePairs.lean), [compilation evidence](evidence/MarkedKohTreePairs-compile.json).

## PositiveCountingRule: Positive counting rule

Main result; pending.

### Article

For $a,b\ge4$ and $2\le r\le\lfloor(ab-2)/2\rfloor$,
\[
 m_{(ab-r-2,r,2)}(a,b)=|\mathcal C(a,b,r)|.
\]

[p. 4, §3, Theorem 5 (thm:positive); counted objects defined on p. 3](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: GaussianProductMultiplicity, KohTreeExpansion, MarkedKohTreePairs, QIntegerProductMarkingIdentity.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolyCoeffShift (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/PositiveCountingRule.lean), [compilation evidence](evidence/PositiveCountingRule-compile.json).

## QIntegerProductMarkingIdentity: First-difference coefficients count the admissible markings

Main result; pending.

### Article

A pair of trees contributes $q^\delta\prod_i[d_i+1]_q$. Its center is $D/2$, since $2\delta+\sum_i d_i=D$. If $t-\delta<0$ it contributes zero. Otherwise $t\le D/2$ gives $t-\delta\le(\sum_i d_i)/2$. The product-of-$q$-integers difference identity [4, Lemma 4.2] says that the coefficient of $q^{t-\delta}$ in $(1-q)\prod_i[d_i+1]_q$ is exactly the number of the displayed markings.

[p. 4, §3, proof of Theorem 5, using the marks on p. 3 and Pak–Panova–Swanson [4, Lemma 4.2]](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: MarkedKohTreePairs, QIntegerProductDecomposition.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolyCoeffSub, MathlibPolyCoeffShift (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/QIntegerProductMarkingIdentity.lean), [compilation evidence](evidence/QIntegerProductMarkingIdentity-compile.json).

## BlockSizeFourPairCount: Elementary two-integer rule for blocks of size four

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: GaussianProductMultiplicity, TwoRowRectangleChainDecomposition, QIntegerProductDecomposition.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPolyCoeffSub, MathlibPolyCoeffShift (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/BlockSizeFourPairCount.lean), [compilation evidence](evidence/BlockSizeFourPairCount-compile.json).

## TwoRowRectangleChainDecomposition: Chain decomposition and Gaussian enumeration of a two-row rectangle

Main result; pending.

### Article

For $c\ge0$, partitions $(x,y)$ with $0\le y\le x\le c$ split into chains indexed by $0\le j\le\lfloor c/2\rfloor$. The chain starts at $(j,j)$, follows $(x,j)$ to $(c-j,j)$ and then follows $(c-j,y)$ to $(c-j,c-j)$. A pair belongs to chain $j=\min(y,c-x)$, proving disjointness and coverage. Its rank generating function is $q^{2j}[2c-4j+1]_q$. Thus
\[
 \begin{bmatrix}c+2\\2\end{bmatrix}_q=\sum_{j=0}^{\lfloor c/2\rfloor}q^{2j}[2c-4j+1]_q.
\]

[p. 4, §4, proof of Corollary 6](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, Positive counts for three-row Foulkes constituents with last part two, p. 4, §4, first paragraph of the proof of Corollary 6. The pinned defect report has no finding for this endpoint. The owner’s polynomial convention is implemented in ℚ[X] using the same Gaussian polynomial and q-integer definitions as GaussianRectangleEnumeration. The two finite intervals trace the horizontal and vertical segments and count their common corner once. The membership equivalence gives coverage, disjointness and the index min(y, c − x). https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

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
∀ c : Nat,
  let rectangle : Finset (Nat × Nat) :=
    Finset.filter (fun p : Nat × Nat => p.2 ≤ p.1)
      (Finset.product (Finset.Icc 0 c) (Finset.Icc 0 c))
  let indices := Finset.range (c / 2 + 1)
  let chain : Nat → Finset (Nat × Nat) := fun j =>
    Finset.image (fun x => (x, j)) (Finset.Icc j (c - j)) ∪
      Finset.image (fun y => (c - j, y)) (Finset.Ioc j (c - j))
  let q : Polynomial Rat := Polynomial.X
  (∀ (p : Nat × Nat) (j : Nat),
    (j ∈ indices ∧ p ∈ chain j) ↔
      p ∈ rectangle ∧ j = min p.2 (c - p.1)) ∧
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

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: GaussianRectangleEnumeration.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/QIntegerProductDecomposition.lean), [compilation evidence](evidence/QIntegerProductDecomposition-compile.json).

## RepeatedThirdWeightCorrection: Correction for a repeated third-weight-one monomial

Main result; pending.

### Article

The inspected 2020 NSF copy of [3], Proposition 4.5 on PDF p. 10, counts a repeated third-weight-one monomial using $[a]_q$; its second-coordinate contribution is $\sum_{j=0}^{a-1}q^{2j}=[a]_{q^2}$. The propagated individual formula in Proposition 4.8, PDF p. 12, differs accordingly.

[p. 4, §5, source correction to the inspected NSF preprint [3], Propositions 4.5 and 4.8 on that PDF's pp. 10 and 12](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: UnorderedCoordinatePairGeneratingFunction, LowThirdWeightFormulas, SixTermWeylExpansion.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/RepeatedThirdWeightCorrection.lean), [compilation evidence](evidence/RepeatedThirdWeightCorrection-compile.json).

## RepeatedWeightCounterexample: Multiplicity at a = b = 4 and shape (11,3,2)

Main result; pending.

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

```lean
-- pending
```

Immediate internal dependencies: RepeatedThirdWeightCorrection, LowThirdWeightFormulas, SixTermWeylExpansion.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/RepeatedWeightCounterexample.lean), [compilation evidence](evidence/RepeatedWeightCounterexample-compile.json).

## SwapDifferenceCancellation: Cancellation of the repeated-weight error in the swap difference

Main result; pending.

### Article

Attribution is to the inspected preprint version; the publisher PDF was inaccessible. The error is symmetric in $a,b$ and cancels in their swap difference, so this computation does not refute their comparison proposition or its corollary.

[p. 4, §5, limits of the correction to the inspected preprint](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: RepeatedThirdWeightCorrection, GaussianRectangleEnumeration, SixTermWeylExpansion.

Existing repository dependencies: none.

Immediate external dependencies: AxiomMathGaussianPolynomial, MathlibFractionField (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/SwapDifferenceCancellation.lean), [compilation evidence](evidence/SwapDifferenceCancellation-compile.json).

## ComplexSpechtModule: Complex polytabloid Specht module

Prerequisite; pending.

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

Translation source: portal. The plan assigns the definition of the column antisymmetrizer, polytabloid and Specht module to the Alphabeta Math Library portal. The pinned English article’s Section 1 supplies the Foulkes context. The owner clarified that the multiplicity uses Hom from the actual complex Specht representation to the Foulkes module. The first component therefore uses Tau Ceti’s concrete polytabloid representation with coefficients in Complex. The pinned defect ledger concerns other statements, including the repeated-weight error in the inspected preprints. Section 5 records that the publisher PDF was inaccessible. Lean checked the definition with axioms propext, Classical.choice and Quot.sound. https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/def-column-antisymmetrizer-polytabloid-and-specht-module.md#L33-L57 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json https://github.com/TauCetiProject/TauCeti/blob/b2350004c40546f72a9ed4f47921b94b9517174e/TauCeti/RepresentationTheory/Symmetric/Specht/Module.lean#L300-L403 https://github.com/TauCetiProject/TauCeti/blob/b2350004c40546f72a9ed4f47921b94b9517174e/TauCeti/GroupTheory/Perm/Inversion.lean#L92-L125 [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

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
        (-1 : Intˣ) ^ (inversions σ).card) ∧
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
      (∀ σ : Equiv.Perm L, σ = 1) ∧
      (∀ σ : Equiv.Perm (Fin n), σ = 1 ∧ Equiv.Perm.sign σ = 1) ∧
      (∀ t u : T, t = u) ∧
      (∀ t : T, TauCeti.YoungTableau.colSubgroup t = ⊥ ∧ κ t = 1 ∧
        e t = MonoidAlgebra.single (TauCeti.YoungTableau.tabloid t) (1 : Complex)) ∧
      Nonempty (S.toSubmodule ≃ₗ[Complex] Complex)) } := fun n shape => by
  classical
  let D := YoungDiagram.ofPartition shape
  let G := Equiv.Perm (Fin D.card)
  let T := TauCeti.YoungTableau D
  let L := Set.Icc (1 : Nat) n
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
    rw [signInversions n, ← inversionMap σ, Finset.card_map]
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
    refine ⟨?_, ?_, sameTableau, ?_, ?_⟩
    · intro σ
      apply Equiv.ext
      intro i
      have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
      omega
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
    · obtain ⟨t⟩ := TauCeti.YoungTableau.nonempty D
      let _ : Nonempty T := ⟨t⟩
      have hrange : Set.range e = {e t} :=
        Set.range_eq_singleton (fun u => congrArg e (sameTableau u t))
      apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      rw [Module.finrank_self]
      change Module.finrank Complex (Submodule.span Complex (Set.range e)) = 1
      rw [hrange]
      exact _root_.finrank_span_singleton (eNonzero t)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauComplexSpecht (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ComplexSpechtModule.json), [proof](FoulkesThreeRow/ComplexSpechtModule.lean), [compilation evidence](evidence/ComplexSpechtModule-compile.json).

## TrivialInductionCosetPermutation: Induction of the trivial module on left cosets

Prerequisite; pending.

### Article

No original article statement.

### Alphabeta Math

Let $G$ be a finite group and let $H\le G$. Inducing the trivial complex
representation of $H$ to $G$ gives the permutation representation of $G$ on the
left coset set $G/H$.

[Alphabeta Math Library, Statement](https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/thm-induction-of-the-trivial-representation-is-the-permutation-representation-on-left-cosets.md#L29-L31)

### Lean statement

Translation source: portal. The plan supplies this endpoint through the Alphabeta Math Library statement at lines 29–31. The owner's actual-module convention is reflected in the isomorphism of finite-dimensional complex representations with the left-coset permutation action. The pinned defect ledger's repeated-weight finding concerns a separate formula in the consulted Dörfler–Ikenmeyer–Panova preprints. The English draft records that the publisher PDF was inaccessible. https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/thm-induction-of-the-trivial-representation-is-the-permutation-representation-on-left-cosets.md#L29-L31 [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem TrivialInductionCosetPermutation : ∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
  Nonempty (CategoryTheory.Iso
    (TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex)))
    (FDRep.ofShrink (Representation.ofMulAction Complex G (G ⧸ H))))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauTrivialInduction, TauFiniteInduction (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TrivialInductionCosetPermutation.json), [proof](FoulkesThreeRow/TrivialInductionCosetPermutation.lean), [compilation evidence](evidence/TrivialInductionCosetPermutation-compile.json).

## FrobeniusCharacteristicMap: Frobenius characteristic of a complex class function

Prerequisite; pending.

### Article

No original article statement.

### Alphabeta Math

Fix $n\ge0$ and let $\mathrm{cf}(S_n)$ be the complex vector space of class
functions on $S_n$
([[def-class-function-and-the-space-of-complex-class-functions]]). For
$f\in\mathrm{cf}(S_n)$ and a partition $\rho\vdash n$ let $f(\rho)$ denote the
common value of $f$ on permutations of cycle type $\rho$, which is well defined
because cycle type determines the conjugacy class
([[cor-symmetric-conjugacy-classes-are-indexed-by-cycle-types]]). Let

$$z_\rho:=\prod_{i\ge1}i^{m_i(\rho)}m_i(\rho)!,$$

where $m_i(\rho)$ is the number of parts of $\rho$ equal to $i$; this is the
order of the centralizer of an element of cycle type $\rho$
([[thm-centralizer-cardinality-from-cycle-type]]), so $z_\rho$ is a positive
integer. The **Frobenius characteristic** of $f$ is

$$\operatorname{ch}(f):=\sum_{\rho\vdash n}f(\rho)\,\frac{p_\rho}{z_\rho}\in\Lambda_{\mathbb C}^n,\qquad \Lambda_{\mathbb C}:=\mathbb C\otimes_{\mathbb Z}\Lambda .$$

The sum is finite and well defined because $\{p_\rho:\rho\vdash n\}$ is a
$\mathbb Q$-basis of $\Lambda_{\mathbb Q}^n$
([[prop-power-sums-form-a-rational-not-integral-stable-basis]]); equivalently
the family $\{p_\rho/z_\rho:\rho\vdash n\}$ is a $\mathbb Q$-basis of
$\Lambda_{\mathbb Q}^n$ and is orthogonal for the Hall form, with
$\langle p_\rho/z_\rho,p_\sigma/z_\sigma\rangle_H=\delta_{\rho\sigma}/z_\rho$
([[cor-power-sums-are-orthogonal-for-the-hall-inner-product]]). The codomain is
$\Lambda_{\mathbb C}$, not $\Lambda_{\mathbb Q}$: for an arbitrary complex class
function the coefficients $f(\rho)/z_\rho$ are complex. If all values of $f$
lie in $\mathbb Q$, then $\operatorname{ch}(f)\in\Lambda_{\mathbb Q}^n$; the
dictionary theorems proved later on this page show that every virtual character
of $S_n$ is rational-valued, and in fact integral-valued, so that its
characteristic lies in the integral lattice $\Lambda^n$.

Writing $\mathrm{cf}_S:=\bigoplus_{n\ge0}\mathrm{cf}(S_n)$, the map
$\operatorname{ch}:\mathrm{cf}_S\to\Lambda_{\mathbb C}$ is defined degreewise by
the displayed formula on each $\mathrm{cf}(S_n)$. It is $\mathbb C$-linear on
each summand, because evaluation $f\mapsto f(\rho)$ and scalar multiplication
are linear. Its restriction to the character ring
$R_S=\bigoplus_{n\ge0}R(S_n)$ is the Frobenius characteristic dictionary
studied in the remaining items of this page. No choice principle is used.

[Alphabeta Math Library, Definition](https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/def-frobenius-characteristic-map.md#L49-L86)

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauFrobeniusSchur, TauFrobeniusCycleAverage, TauCyclePartitionComparison, MathlibSymmetricPolynomials (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/FrobeniusCharacteristicMap.lean), [compilation evidence](evidence/FrobeniusCharacteristicMap-compile.json).

## CompleteHomogeneousPowerSumExpansion: Power-sum expansion of complete homogeneous functions

Prerequisite; pending.

### Article

No original article statement.

### Alphabeta Math

Work in $\Lambda_{\mathbb Q}=\mathbb Q\otimes_{\mathbb Z}\Lambda$. For a
partition $\rho$ write
$m_i(\rho):=\#\{j:\rho_j=i\}$ and
$z_\rho:=\prod_{i\ge1}i^{m_i(\rho)}m_i(\rho)!$
([[def-partition-young-diagram-and-conjugate-partition]],
[[def-power-sum-and-complete-homogeneous-symmetric-polynomials]]).

For partitions $\lambda$ and $\rho$ of the same integer, let $N(\lambda,\rho)$
be the number of ways to distribute the cycles of a permutation $w$ of cycle
type $\rho$ among the $\ell(\lambda)$ rows, labelled $1,\dots,\ell(\lambda)$,
so that row $j$ receives cycles whose lengths sum to $\lambda_j$. Cycles of
equal length count as **distinct** here, because they are distinct cycles of
$w$; equivalently,

$$N(\lambda,\rho)=\sum_{(m_i^{(j)})}\ \prod_{i\ge1}\frac{m_i(\rho)!}{\prod_j m_i^{(j)}!},$$

the sum over all matrices $(m_i^{(j)})$ of nonnegative integers with
$\sum_j m_i^{(j)}=m_i(\rho)$ for every $i$ and
$\sum_i i\,m_i^{(j)}=\lambda_j$ for every $j$; each summand is the product
over $i$ of the number of ways to assign the $m_i(\rho)$ labelled cycles of
length $i$ to rows with the prescribed multiplicities $m_i^{(j)}$, so
$N(\lambda,\rho)$ is a nonnegative integer. Then

$$h_\lambda=\sum_{\rho\vdash|\lambda|}N(\lambda,\rho)\,\frac{p_\rho}{z_\rho}\qquad\text{in }\Lambda_{\mathbb Q}.$$

In particular $h_d=\sum_{\rho\vdash d}p_\rho/z_\rho$ for every $d\ge0$.

[Alphabeta Math Library, Statement](https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/lem-complete-homogeneous-expansion-in-power-sums.md#L37-L62)

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauCompleteHomogeneousCycleAverage, MathlibSymmetricPolynomials (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/CompleteHomogeneousPowerSumExpansion.lean), [compilation evidence](evidence/CompleteHomogeneousPowerSumExpansion-compile.json).

## ComplexCharacterFrobeniusReciprocity: Frobenius reciprocity for complex characters

Prerequisite; pending.

### Article

No original article statement.

### Alphabeta Math

Let $G$ be a finite group, let $H\le G$, let $\chi$ be a complex character of
$H$, and let $\psi$ be a complex character of $G$. Then

$$\langle \operatorname{Ind}_H^G\chi,\psi\rangle_G = \langle \chi,\operatorname{Res}_H^G\psi\rangle_H.$$

[Alphabeta Math Library, Statement](https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/cor-frobenius-reciprocity-for-complex-characters.md#L28-L31)

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauFrobeniusReciprocity, TauCharacterHomPairing, TauCharacterPairingSymmetry (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/ComplexCharacterFrobeniusReciprocity.lean), [compilation evidence](evidence/ComplexCharacterFrobeniusReciprocity-compile.json).

## MackeyRestrictionFormula: Mackey’s double-coset formula for restricting an induced character

Prerequisite; pending.

### Article

No original article statement.

### Alphabeta Math

Let $G$ be a finite group, let $H,K\le G$, let $\chi$ be the character of a
finite-dimensional complex representation $W$ of $H$, and let $S\subseteq G$ be
a set of representatives for $K\backslash G/H$. Then

$$ \operatorname{Res}_K^G\operatorname{Ind}_H^G\chi = \sum_{s\in S} \operatorname{Ind}_{K\cap sHs^{-1}}^K \Bigl(\operatorname{Res}_{K\cap sHs^{-1}}^{sHs^{-1}}\,{}^s\chi\Bigr). $$

[Alphabeta Math Library, Statement](https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/thm-mackey-double-coset-formula-for-restricting-an-induced-character.md#L29-L33)

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: OwnerOrdinaryMackey (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/MackeyRestrictionFormula.lean), [compilation evidence](evidence/MackeyRestrictionFormula-compile.json).

## StableSchurBialternant: Stable Schur function by bialternants

Prerequisite; pending.

### Article

No original article statement.

### Alphabeta Math

For a partition $\lambda$ and an integer $N\ge\ell(\lambda)$, pad $\lambda$
with zero parts to length $N$ and set
$\delta_N=(N-1,N-2,\ldots,0)$. Define the alternating polynomial
$$a_{\lambda+\delta_N}(x_1,\ldots,x_N):=\det\bigl(x_i^{\lambda_j+N-j}\bigr)_{1\le i,j\le N},$$
and define $a_{\delta_N}$ by the same formula with $\lambda=\varnothing$.
The finite-rank Schur polynomial is
$$s_\lambda(x_1,\ldots,x_N):=\frac{a_{\lambda+\delta_N}(x_1,\ldots,x_N)}{a_{\delta_N}(x_1,\ldots,x_N)}.$$
For $0\le N<\ell(\lambda)$, define $s_\lambda(x_1,\ldots,x_N):=0$.
Thus a component is specified at every rank, including rank zero; empty
determinants have value $1$.

**Well-definedness and stability.** The exponents $\lambda_j+N-j$ are
strictly decreasing, so the numerator is alternating. Setting $x_i=x_j$
makes it zero; the factor theorem therefore gives divisibility by each
$x_i-x_j$ in $\mathbb Z[x_1,\ldots,x_N]$. These pairwise nonassociate prime
factors therefore have product $a_{\delta_N}$ dividing the numerator, so the quotient is an
integral polynomial. Since numerator and denominator both change by the sign
of a variable permutation, their quotient is symmetric. Its degree is
$|\lambda|$.

If $N+1>\ell(\lambda)$, setting $x_{N+1}=0$ in the rank-$(N+1)$ numerator
and denominator expands each determinant along its last row; both resulting
minors have the common factor $x_1\cdots x_N$, and after cancelling it the
quotient is exactly the rank-$N$ quotient. At the remaining boundary
$N+1=\ell(\lambda)>0$, every exponent in the rank-$(N+1)$ numerator
is positive, so its last row becomes zero when $x_{N+1}=0$.
The denominator specializes to
$(x_1\cdots x_N)a_{\delta_N}$, a nonzero polynomial (equal to $1$ when
$N=0$). Specializing the polynomial identity
$a_{\lambda+\delta_{N+1}}=a_{\delta_{N+1}}s_\lambda$
and cancelling this nonzero polynomial shows that the specialized Schur
polynomial is zero, as required by the rank-$N$ definition. Below this
boundary both components are zero. Hence these polynomials form a
compatible sequence in the inverse limit
[[def-stable-graded-ring-of-symmetric-functions]], defining
$s_\lambda\in\Lambda^{|\lambda|}$. With the empty determinant equal to $1$,
$s_{\varnothing}=1$. The partition length and padding convention is that of
[[def-partition-young-diagram-and-conjugate-partition]].

At the minimal rank $N=1$, the one-box partition gives
$s_{(1)}(x_1)=x_1$ directly from the quotient; its stable sequence is
nonzero.

[Alphabeta Math Library, Definition](https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/def-stable-schur-function-by-bialternants.md#L29-L70)

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauSchurPolynomial, TauSchurBialternant (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesThreeRow/StableSchurBialternant.lean), [compilation evidence](evidence/StableSchurBialternant-compile.json).
