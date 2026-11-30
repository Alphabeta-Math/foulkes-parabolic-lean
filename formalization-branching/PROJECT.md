# Project

## RisingFactorial: Rising factorial

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

For an indeterminate $x$ and $n\in\mathbb{N}$, the **rising factorial** is

$$x^{\overline{0}}:=1,\qquad x^{\overline{n}}:=x(x+1)\cdots(x+n-1)\quad(n\geq1).$$

Thus $x^{\overline{1}}=x$, $x^{\overline{2}}=x(x+1)$, and
$x^{\overline{n}}$ is the upward analogue of the falling factorial notation
introduced in [[def-factorial-and-falling-factorial]].

[Alphabeta Math Library, def-rising-factorial, lines 32–38](https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/def-rising-factorial.md#L32-L38)

### Lean statement

Translation source: portal. The plan selects the standalone Alphabeta Math Library item def-rising-factorial, lines 32–38. Following the owner's instruction to reuse exact Mathlib results, the translation uses ascPochhammer for the polynomial in the indeterminate X. Lean verified the empty product 1, the successor formula that appends X + n, and the displayed cases n = 1 and n = 2. The pinned defect ledger has no finding that applies to this definition. https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/def-rising-factorial.md#L32-L38 [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
def RisingFactorial : ∀ (R : Type*) [Semiring R], Nat → Polynomial R := @ascPochhammer
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: RisingFactorialProduct, PochhammerPolynomial (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RisingFactorial.json), [proof](FoulkesBranching/RisingFactorial.lean), [compilation evidence](evidence/RisingFactorial-compile.json).

## VandermondeIdentity: Vandermonde identity

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

For all $m, n, k \in \mathbb{N}$, in $\mathbb{N}$,

$$\binom{m+n}{k} \;=\; \sum_{i<k+1}\binom{m}{i}\binom{n}{\,k-i\,},$$

the sum running over $i = 0, 1, \dots, k$ and $k-i$ being an ordinary difference
throughout that range. **No restriction relating $k$ to $m$ and $n$ is needed**:
the terms with $i > m$ or $k-i > n$ vanish because the corresponding binomial
coefficients are $0$ ([[def-binomial-coefficient]]).

[Alphabeta Math Library, thm-vandermonde-identity, lines 40–47](https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/thm-vandermonde-identity.md#L40-L47)

### Lean statement

Translation source: portal. The plan selects Alphabeta Math Library item thm-vandermonde-identity, lines 40–47, as the source. The sum includes every index from 0 through k, so natural subtraction agrees with ordinary subtraction at each index. The checked defect report has no finding affecting this identity. The owner clarifies that branching nonvanishing is an established partial result and the full Foulkes positive decomposition remains unresolved. That clarification leaves this arithmetic statement unchanged. https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/thm-vandermonde-identity.md#L40-L47 [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem VandermondeIdentity : ∀ (m n k : Nat), Nat.choose (m + n) k = Finset.sum (Finset.range (k + 1)) (fun i => Nat.choose m i * Nat.choose n (k - i))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: VandermondeSum (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/VandermondeIdentity.json), [proof](FoulkesBranching/VandermondeIdentity.lean), [compilation evidence](evidence/VandermondeIdentity-compile.json).

## FiniteDimensionalSlTwoRepresentations: Finite-dimensional representations of sl₂

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $\mathfrak{sl}_2$ be the three-dimensional Lie algebra of
[[def-special-linear-lie-algebra-sl-two|The special linear Lie algebra $\mathfrak{sl}_2$]] with its basis $(e,f,h)$, and let
$V$ be a finite-dimensional module over it
([[def-representation-of-a-lie-algebra]]).

(i) $V$ is a direct sum of irreducible submodules.
(ii) If $V\ne0$ is irreducible, there is an integer $m\ge0$ with
$\dim V=m+1$ and with $h$ acting diagonalisably with eigenvalues
$m,m-2,\dots,-m$, each on a one-dimensional subspace.
(iii) For arbitrary finite-dimensional $V\ne0$, the operator $h$ acts
diagonalisably on $V$ with integer eigenvalues.

[Alphabeta Math Library, thm-finite-dimensional-representations-of-sl-two, lines 26–36](https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/thm-finite-dimensional-representations-of-sl-two.md#L26-L36)

### Lean statement

Translation source: portal. Alphabeta Math Library, thm-finite-dimensional-representations-of-sl-two, lines 26–36, supplies the statement for this portal-only prerequisite. The portal's given assumptions specify ℂ and the standard basis (e, f, h), with h = E₀₀ − E₁₁. The owner's request preserves the actual module and rules out replacing the branching theorem with a numerical identity conditional on an assumed sl₂ decomposition. Complete reducibility is a conclusion here. The supplied defect report was fully readable and all nine findings concern other results. https://github.com/Alphabeta-Math/alphabetamath/blob/4790dfb4c8e98c6f0239da1ed091f7530d32d465/items/thm-finite-dimensional-representations-of-sl-two.md#L26-L36 [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem FiniteDimensionalSlTwoRepresentations : let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
∀ (V : Type*) [AddCommGroup V] [Module Complex V]
  [LieRingModule L V] [LieModule Complex L V] [FiniteDimensional Complex V],
  let h : L := LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : Complex)
  let H := LieModule.toEnd Complex L V h
  (∃ (k : Nat) (S : Fin k → LieSubmodule Complex L V),
    DirectSum.IsInternal (fun i => LieSubmodule.toSubmodule (S i)) ∧
      ∀ i, LieModule.IsIrreducible Complex L (S i)) ∧
  (Nontrivial V → LieModule.IsIrreducible Complex L V →
    ∃ m : Nat,
      Module.finrank Complex V = m + 1 ∧
      (∃ b : Module.Basis (Fin (m + 1)) Complex V,
        ∀ i, H (b i) = ((m : Complex) - 2 * (Fin.val i : Complex)) • b i) ∧
      ∀ i : Fin (m + 1),
        Module.finrank Complex
          (Module.End.eigenspace H ((m : Complex) - 2 * (Fin.val i : Complex))) = 1) ∧
  (Nontrivial V →
    ∃ b : Module.Basis (Fin (Module.finrank Complex V)) Complex V,
      ∀ i, ∃ z : Int, H (b i) = (z : Complex) • b i)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: SlTwoDirectSum, SlTwoStandardClassification, SlTwoStandardWeights, SlTwoComplements, LieSubmoduleAtomIrreducible, LieSubmoduleAtomDecompositionSource, SlTwoIrreducibleClassification, SlTwoStandardDiagonalBasisElement, SlTwoStandardDiagonalAction (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FiniteDimensionalSlTwoRepresentations.json), [proof](FoulkesBranching/FiniteDimensionalSlTwoRepresentations.lean), [compilation evidence](evidence/FiniteDimensionalSlTwoRepresentations-compile.json).

## InitialLeviHighestLine: Existence and uniqueness of the starting Levi-highest line

Main result; compiled and axiom-checked.

### Article

All indices for $GL_m$ are zero based. Let $\gamma_0\ge\cdots\ge
\gamma_{m-1}\ge0$ be integers, $m\ge2$, and let $V=L_\gamma$ carry a
positive $U(m)$-invariant Hermitian form, with $E_{ij}^*=E_{ji}$. Put
$F=E_{10}$, $E=E_{01}$, $H=E_{00}-E_{11}$, and
\[
 W=\exp(F)\exp(-E)\exp(F).
\]
On the first two coordinates $W$ is the unitary matrix
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
For an empty product or sum below use one or zero, respectively.

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Let $w$ be a unit vector of weight
\[
 (\gamma_0-S,\gamma_1,c_2,\ldots,c_{m-1})
\]
highest for the Levi on rows $1,\ldots,m-1$; branching gives a unique
such line. It has $H$-weight $k$.

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 1, setup preceding Theorem 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=1)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, A root-string moment proof of branching nonvanishing, p. 1, setup preceding Theorem 1. The pinned PDF and TeX agree, and the defect ledger records no defect for this endpoint. The owner request explicitly preserves the actual irreducible polynomial GL representation, the signed Weyl operator on zero-based axes 0 and 1, and unit normalization. Lean uses m = n + 2 and indexes the tail by Fin n, giving the empty sum at rank two. [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem InitialLeviHighestLine : ∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (B : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex),
  (∀ x y : V, B y x = star (B x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (B x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    B (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = B x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), B (dE i j x) y = B x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j))) →
  let p := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S := Finset.sum Finset.univ s
  let k := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + ((j.val : Int) + 2)
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n,
    2 ≤ (j.val : Int) + 2 ∧ (j.val : Int) + 2 ≤ b j ∧
      a j = γ 1 - γ (Fin.succ (Fin.succ j)) + ((j.val : Int) + 2)) ∧
  ∃! L : Submodule Complex V,
    Module.finrank Complex L = 1 ∧
    (∀ v : V, v ∈ L ↔ v ∈ TauCeti.weightSpace ρ μ ∧
      ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j v = 0) ∧
    (∃ w : V, w ∈ L ∧ B w w = 1) ∧
    (∀ v : V, v ∈ L → H v = (k : Complex) • v)
```

Immediate internal dependencies: WeylRootPowerOverlapTransfer.

Existing repository dependencies: none.

Immediate external dependencies: RationalWeylModel, WeylModelRationality, PolynomialDeterminantTwist, WeylTensorTwistEquivalence, PolynomialityTransport, HighestWeightEquivalence, WeylRestrictionDecomposition, WeylBranchMultiplicity, InterlacingMembership, WeylHighestWeightMultiplicity, WeylHighestTransvection, WeylWeightDifferential, WeylDifferential, BlockRestrictionDifferential, WeylHermitianForm, UnitaryRestrictionIrreducible, ContravariantFormScalar, FirstAxisWeylWord, GLRootCoordinatePoints, AdditivePointParameter, GLRootCoordinateTangent, CoordinateTangentPairing, ComodulePointMatrixCoefficient, ComoduleTangentMatrixCoefficient, ReducedCoordinatePointSeparation, BranchingPermutedRoots, BranchingPermutedWeight, BranchingDifferentialIrreducibility, BranchingLieHighestWeightUniqueness, BranchingLieTopLine, BranchingRootPolynomialExpansion, BranchingTransvectionAddition, BranchingLieHighestFromGroup, BranchingCyclicHighestLine, BranchingAdditiveTangentPowers, BranchingCentralScalarAction, BranchingBlockDiagonalTorus, BranchingFiniteRootExponential (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/InitialLeviHighestLine.json), [proof](FoulkesBranching/InitialLeviHighestLine.lean), [compilation evidence](evidence/InitialLeviHighestLine-compile.json).

## RootPowerBranchingNonvanishing: Theorem 1. Root-power overlap for the two omitted-axis Levis

Main result; compiled and axiom-checked.

### Article

We give an explicit nonzero root-power pairing between highest-weight lines
for the two Levis omitting the first and second axes in an irreducible
polynomial representation of $\mathrm{GL}_m$, for arbitrary $m\ge2$.

All indices for $GL_m$ are zero based. Let $\gamma_0\ge\cdots\ge
\gamma_{m-1}\ge0$ be integers, $m\ge2$, and let $V=L_\gamma$ carry a
positive $U(m)$-invariant Hermitian form, with $E_{ij}^*=E_{ji}$. Put
$F=E_{10}$, $E=E_{01}$, $H=E_{00}-E_{11}$, and
\[
 W=\exp(F)\exp(-E)\exp(F).
\]
On the first two coordinates $W$ is the unitary matrix
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
For an empty product or sum below use one or zero, respectively.

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Let $w$ be a unit vector of weight
\[
 (\gamma_0-S,\gamma_1,c_2,\ldots,c_{m-1})
\]
highest for the Levi on rows $1,\ldots,m-1$; branching gives a unique
such line. It has $H$-weight $k$.

For integers $b,d\ge0$ with $b+d\le k$, put
\[
 h=k-b-d,\qquad v_b=F^bw,\qquad z_d=WF^dw.
\]
These are nonzero highest vectors for the Levis omitting row $0$ and
row $1$, of respective weights
\[
 (\gamma_0-S-b,\gamma_1+b,c_2,\ldots),\qquad
 (\gamma_1+d,\gamma_0-S-d,c_2,\ldots).
\]
Their root-power overlap is
\[
 \boxed{\displaystyle
 \langle z_d,F^h v_b\rangle
 =(-1)^{S+d}\frac{p!}{\prod_{j=2}^{m-1}(b_j)^{\overline{s_j}}}\ne0.}
\]
Consequently every admissible pair of highest lines for these two Levis,
with the same tail and a nonnegative power of $F$, has nonzero overlap.

[Ian Xiao, A root-string moment proof of branching nonvanishing, pp. 1–2, Theorem 1 (main)](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=1)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s reviewed article, A root-string moment proof of branching nonvanishing, states Theorem 1 on pp. 1–2. The pinned PDF and TeX match the reviewed version receipt. The pinned defect report contains no finding for Theorem 1, so the article statement is used. The owner’s input.request clarifies that branching nonvanishing is an established partial result in the open Foulkes positive decomposition problem and requires the actual irreducible polynomial GL representation, the positive unitary-invariant Hermitian form with matrix-unit adjoints, the signed Weyl action on axes 0 and 1, and unit normalization. The type writes m = n + 2 and indexes the tail by Fin n, with the empty sum and product at rank two. The nonnegative integers b, d, and the power in the same-tail conclusion are represented by Nat. Admissibility in that conclusion requires the target ambient weight to equal the source ambient weight shifted by the stated power times the weight of F. The exact Lean type elaborated through the shared compilation slot. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=1 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=2 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem RootPowerBranchingNonvanishing : ∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
    c j ≥ γ (Fin.succ (Fin.succ j))) →
  let index : Fin n → Int := fun j => Int.ofNat j.val + 2
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let bTail : Fin n → Int := fun j => γ 1 - c j + index j
  let aTail : Fin n → Int := fun j => bTail j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  let isInitial : V → Prop := fun w =>
    w ∈ TauCeti.weightSpace ρ μ ∧
      ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0
  let denom : Complex := Finset.prod Finset.univ (fun j : Fin n =>
    (Nat.ascFactorial (Int.toNat (bTail j)) (Int.toNat (s j)) : Complex))
  let leviWeight : Int → Fin (n + 1) → Int := fun A => Fin.cons A c
  let isLeviHighest : Fin (n + 2) → Int → V → Prop := fun omitted A v =>
    (∀ i : Fin (n + 1),
      dE (Fin.succAbove omitted i) (Fin.succAbove omitted i) v =
        (Int.cast (leviWeight A i) : Complex) • v) ∧
    (∀ i j : Fin (n + 1), i < j → dE (Fin.succAbove omitted i) (Fin.succAbove omitted j) v = 0)
  let omittedWeight : Int → Int := fun A => γ 0 - S - (A - γ 1)
  let sourceWeight : Int → Fin (n + 2) → Int :=
    fun B => Fin.cons (omittedWeight B) (leviWeight B)
  let targetWeight : Int → Fin (n + 2) → Int :=
    fun D => Fin.cons D (Fin.cons (omittedWeight D) c)
  let rootWeight : Fin (n + 2) → Int := Fin.cons (-1) (Fin.cons 1 (fun _ : Fin n => 0))
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n, 2 ≤ index j ∧ index j ≤ bTail j ∧
    aTail j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j) ∧
  (∃! L : Submodule Complex V,
    Module.finrank Complex L = 1 ∧
    (∀ v : V, v ∈ L ↔ isInitial v) ∧
    (∃ w : V, w ∈ L ∧ form w w = 1)) ∧
  (∀ (w : V), form w w = 1 → isInitial w →
    H w = (k : Complex) • w ∧
    ∀ (b d : Nat), Int.ofNat b + Int.ofNat d ≤ k →
      let h : Int := k - Int.ofNat b - Int.ofNat d
      let v_b := (F ^ b) w
      let z_d := W ((F ^ d) w)
      let μ_b : Fin (n + 2) → Int :=
        Fin.cons (γ 0 - S - Int.ofNat b) (Fin.cons (γ 1 + Int.ofNat b) c)
      let ν_d : Fin (n + 2) → Int :=
        Fin.cons (γ 1 + Int.ofNat d) (Fin.cons (γ 0 - S - Int.ofNat d) c)
      (v_b ≠ 0 ∧ v_b ∈ TauCeti.weightSpace ρ μ_b ∧
        ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j v_b = 0) ∧
      (z_d ≠ 0 ∧ z_d ∈ TauCeti.weightSpace ρ ν_d ∧
        ∀ i j : Fin (n + 2), i ≠ 1 → j ≠ 1 → i < j → dE i j z_d = 0) ∧
      let overlap := form z_d ((F ^ Int.toNat h) v_b)
      overlap = (-1 : Complex) ^ (Int.toNat S + d) *
        (Nat.factorial (Int.toNat p) : Complex) / denom ∧ overlap ≠ 0) ∧
  ∀ (B D : Int) (h : Nat) (v z : V),
    v ≠ 0 → z ≠ 0 → isLeviHighest 0 B v → isLeviHighest 1 D z →
    (∀ i : Fin (n + 2), targetWeight D i = sourceWeight B i + Int.ofNat h * rootWeight i) →
    form z ((F ^ h) v) ≠ 0
```

Immediate internal dependencies: InitialWeylRootPowerOverlap, RootPowerLeviHighestVectors, WeylRootPowerOverlapTransfer, AdmissibleBranchParameters, InitialLeviHighestLine.

Existing repository dependencies: none.

Immediate external dependencies: WeylTorusSwap, BranchingPermutedWeight, WeylLeviRootTransport, WeylWeightDifferential (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RootPowerBranchingNonvanishing.json), [proof](FoulkesBranching/RootPowerBranchingNonvanishing.lean), [compilation evidence](evidence/RootPowerBranchingNonvanishing-compile.json).

## AdmissibleBranchingOverlapNonvanishing: Nonzero overlap for every admissible pair of highest lines

Main result; compiled and axiom-checked.

### Article

All indices for $GL_m$ are zero based. Let $\gamma_0\ge\cdots\ge
\gamma_{m-1}\ge0$ be integers, $m\ge2$, and let $V=L_\gamma$ carry a
positive $U(m)$-invariant Hermitian form, with $E_{ij}^*=E_{ji}$. Put
$F=E_{10}$, $E=E_{01}$, $H=E_{00}-E_{11}$, and
\[
 W=\exp(F)\exp(-E)\exp(F).
\]
On the first two coordinates $W$ is the unitary matrix
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
For an empty product or sum below use one or zero, respectively.

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Consequently every admissible pair of highest lines for these two Levis,
with the same tail and a nonnegative power of $F$, has nonzero overlap.

Conversely, any admissible source branch
$(B,c_2,\ldots)$ and target branch $(D,c_2,\ldots)$ has
$b=B-\gamma_1$, $d=D-\gamma_1$ and
$h=p-S-b-d$. Thus $h\ge0$ is exactly the theorem's inequality.

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 2, consequence at the end of Theorem 1 and p. 4, Finish the changed-Levi statement; conventions p. 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, A root-string moment proof of branching nonvanishing, p. 2, final consequence of Theorem 1, and p. 4, final paragraph of “Finish the changed-Levi statement,” with the conventions on p. 1. The pinned defect ledger contains no finding or replacement statement for this endpoint. The owner’s input.request fixes the scope to the established partial result in the actual irreducible polynomial representation, with the first two omitted axes and the signed Weyl operator. The type uses m = n + 2 and indexes the common tail by Fin n. Admissibility expresses occurrence of both Levi highest lines and equality of the target weight with the source weight shifted by the nonnegative power of F. Nonvanishing holds for arbitrary nonzero generators of the lines. The signed factorial evaluation for the normalized initial vector is stated in RootPowerBranchingNonvanishing. The endpoint type elaborated through the shared Lean compilation slot. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=1 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=2 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=4 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem AdmissibleBranchingOverlapNonvanishing : ∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  let F := dE 1 0
  let E := dE 0 1
  let _H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
    c j ≥ γ (Fin.succ (Fin.succ j))) →
  let index : Fin n → Int := fun j => Int.ofNat j.val + 2
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let bTail : Fin n → Int := fun j => γ 1 - c j + index j
  let aTail : Fin n → Int := fun j => bTail j + s j
  0 ≤ k →
  let leviWeight : Int → Fin (n + 1) → Int := fun A => Fin.cons A c
  let isLeviHighest : Fin (n + 2) → Int → V → Prop := fun omitted A v =>
    (∀ i : Fin (n + 1),
      dE (Fin.succAbove omitted i) (Fin.succAbove omitted i) v =
        (Int.cast (leviWeight A i) : Complex) • v) ∧
    (∀ i j : Fin (n + 1), i < j →
      dE (Fin.succAbove omitted i) (Fin.succAbove omitted j) v = 0)
  let occurs : Fin (n + 2) → Int → Prop :=
    fun omitted A => ∃ v : V, v ≠ 0 ∧ isLeviHighest omitted A v
  let omittedWeight : Int → Int := fun A => γ 0 - S - (A - γ 1)
  let sourceWeight : Int → Fin (n + 2) → Int :=
    fun B => Fin.cons (omittedWeight B) (leviWeight B)
  let targetWeight : Int → Fin (n + 2) → Int :=
    fun D => Fin.cons D (Fin.cons (omittedWeight D) c)
  let rootWeight : Fin (n + 2) → Int := Fin.cons (-1) (Fin.cons 1 (fun _ : Fin n => 0))
  let weightShift : Int → Int → Int → Prop := fun B D h =>
    ∀ i : Fin (n + 2), targetWeight D i = sourceWeight B i + h * rootWeight i
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n, 2 ≤ index j ∧ index j ≤ bTail j ∧
    aTail j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j) ∧
  (∀ (B D h : Int),
    let b : Int := B - γ 1
    let d : Int := D - γ 1
    (occurs 0 B ∧ occurs 1 D ∧ 0 ≤ h ∧ weightShift B D h) ↔
      (0 ≤ b ∧ 0 ≤ d ∧ b + d ≤ k ∧ h = p - S - b - d)) ∧
  ∀ (B D h : Int) (v z : V),
    v ≠ 0 → z ≠ 0 →
    isLeviHighest 0 B v → isLeviHighest 1 D z →
    0 ≤ h → weightShift B D h →
    form z ((F ^ Int.toNat h) v) ≠ 0
```

Immediate internal dependencies: RootPowerBranchingNonvanishing, AdmissibleBranchParameters.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/AdmissibleBranchingOverlapNonvanishing.json), [proof](FoulkesBranching/AdmissibleBranchingOverlapNonvanishing.lean), [compilation evidence](evidence/AdmissibleBranchingOverlapNonvanishing-compile.json).

## BranchingRaisingCoefficient: Exact branching raising coefficient

Main result; compiled and axiom-checked.

### Article

All indices for $GL_m$ are zero based. Let $\gamma_0\ge\cdots\ge
\gamma_{m-1}\ge0$ be integers, $m\ge2$, and let $V=L_\gamma$ carry a
positive $U(m)$-invariant Hermitian form, with $E_{ij}^*=E_{ji}$. Put
$F=E_{10}$, $E=E_{01}$, $H=E_{00}-E_{11}$, and
\[
 W=\exp(F)\exp(-E)\exp(F).
\]
On the first two coordinates $W$ is the unitary matrix
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
For an empty product or sum below use one or zero, respectively.

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Order the coordinates as $1,2,\ldots,m-1,0$. Then $F$ becomes the
matrix unit $E_{1m}$ in one-based notation. Apply Molev's explicit
branching construction [1, Theorem 2.1, Lemma 2.6, Theorem 2.7,
Lemma 2.13]. Write $\xi_B$ for its highest vector of Levi type
$(B,c_2,\ldots,c_{m-1})$, where $\gamma_1\le B\le\gamma_0$.

The first raising operator is $z_{1m}=E_{1m}$, and Lemma 2.13 gives
\[
 F\xi_B=A_B\xi_{B+1},\qquad
 A_B=(\gamma_0-B)\prod_{i=1}^{m-1}(B-\gamma_i+i).
\tag{1}
\]
This formula is used for $B<\gamma_0$, and $F\xi_{\gamma_0}=0$.
There is no projection or tensor-factor identification in (1):
$[E_{ij},F]=0$ for $1\le i<j\le m-1$.

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 2, Exact branching input and the moment formula, equation (1), citing Molev Lemma 2.13; conventions p. 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s reviewed article, page 2, equation (1), with the conventions on page 1, supplies this endpoint. The pinned defect report has no finding for it. The Lean statement uses the actual differential of the irreducible polynomial GL representation and keeps the given positive unitary-invariant Hermitian form and matrix-unit adjoints, as requested by the owner. The rotated highest vector fixes the common scale of the branch vectors through Molev’s equation (2.10) and Lemma 2.6. The Weyl representative uses the article’s lower, upper, lower transvection word. The owner identifies branching nonvanishing as a proved partial result in the unresolved full Foulkes decomposition problem. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=2 https://arxiv.org/pdf/math/0211289v2 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem BranchingRaisingCoefficient : ∀ (n : Nat) (V : Type*) [AddCommGroup V] [Module Complex V]
  (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
  (hPolynomial : TauCeti.IsPolynomialRep ρ),
  Representation.IsIrreducible ρ →
  ∀ (γ : Fin (n + 2) → Int) (c : Fin n → Int),
    Antitone γ →
    (∀ i, 0 ≤ γ i) →
    (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
      c j ≥ γ (Fin.succ (Fin.succ j))) →
    let p : Int := γ 0 - γ 1
    let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
    let S : Int := Finset.sum Finset.univ s
    let k : Int := p - S
    let b : Fin n → Int := fun j =>
      γ 1 - c j + Int.ofNat (Fin.val (Fin.succ (Fin.succ j)))
    let _a : Fin n → Int := fun j => b j + s j
    0 ≤ k →
    let X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V := fun i j =>
      TauCeti.IsRationalRep.differential
        (TauCeti.IsPolynomialRep.isRationalRep hPolynomial) (Matrix.single i j 1)
    let F := X 1 0
    let _E := X 0 1
    let _H := X 0 0 - X 1 1
    let _W := ρ (TauCeti.transvectionWeylElement (A := Complex)
      (show (1 : Fin (n + 2)) ≠ 0 from Fin.succ_ne_zero (0 : Fin (n + 1))))
    ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
      (∀ x y : V, star (form y x) = form x y) →
      (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
      (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
        form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
      (∀ (i j : Fin (n + 2)) (x y : V), form (X i j x) y = form x (X j i y)) →
      let axis : Fin (n + 2) → Fin (n + 2) := Fin.lastCases 0 Fin.succ
      ∀ (top : V), top ≠ 0 →
        (∀ i : Fin (n + 2), X (axis i) (axis i) top = (γ i : Complex) • top) →
        (∀ i j : Fin (n + 2), i < j → X (axis i) (axis j) top = 0) →
        let μ : Int → Fin (n + 1) → Int := fun B => Fin.cases B c
        let shiftedDiagonal : Fin (n + 1) → Module.End Complex V := fun i =>
          X (Fin.succ i) (Fin.succ i) - (Fin.val i : Complex) • 1
        let lowering : Fin (n + 1) → Module.End Complex V := fun i =>
          Finset.sum (Finset.powerset (Finset.Ioi i)) fun intermediates =>
            let path := Finset.sort intermediates
            let complement := Finset.sort (Finset.Ioi i \ intermediates)
            let rows := List.map Fin.succ path ++ [0]
            let columns := List.map Fin.succ (i :: path)
            List.prod (List.zipWith X rows columns) *
              List.prod (List.map (fun j => shiftedDiagonal i - shiftedDiagonal j) complement)
        let ξ : Int → V := fun B =>
          (List.prod (List.ofFn fun i : Fin (n + 1) =>
            lowering i ^ Int.toNat (γ (Fin.castSucc i) - μ B i))) top
        let A : Int → Int := fun B => (γ 0 - B) *
          Finset.prod (Finset.univ : Finset (Fin (n + 1))) (fun i =>
            B - γ (Fin.succ i) + Int.ofNat (Fin.val (Fin.succ i)))
        (∀ j : Fin n, Int.ofNat (Fin.val (Fin.succ (Fin.succ j))) ≤ b j) ∧
        (∀ B : Int, γ 1 ≤ B → B ≤ γ 0 →
          ξ B ≠ 0 ∧
          (∀ i : Fin (n + 1), X (Fin.succ i) (Fin.succ i) (ξ B) = (μ B i : Complex) • ξ B) ∧
          (∀ i j : Fin (n + 1), i < j → X (Fin.succ i) (Fin.succ j) (ξ B) = 0) ∧
          (B < γ 0 → F (ξ B) = (A B : Complex) • ξ (B + 1))) ∧
        F (ξ (γ 0)) = 0 ∧
        (∀ i j : Fin (n + 1), i < j → Commute (X (Fin.succ i) (Fin.succ j)) F)
```

Immediate internal dependencies: MolevNormalizedLowererHighestness, MolevCapelliScalarAction, MolevCapelliRaiseLowerEvaluation.

Existing repository dependencies: none.

Immediate external dependencies: GelfandTsetlinLines, WeylBranchMultiplicity, InterlacingMembership, WeylDifferential, BlockRestrictionDifferential, MatrixUnitProducts, PolynomialityTransport, MathlibPrimitiveSlTwoString, RationalDifferentialInvariantSubspaces (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BranchingRaisingCoefficient.json), [proof](FoulkesBranching/BranchingRaisingCoefficient.lean), [compilation evidence](evidence/BranchingRaisingCoefficient-compile.json).

## BranchingSquaredNorm: Exact branching squared norm

Main result; compiled and axiom-checked.

### Article

All indices for $GL_m$ are zero based. Let $\gamma_0\ge\cdots\ge
\gamma_{m-1}\ge0$ be integers, $m\ge2$, and let $V=L_\gamma$ carry a
positive $U(m)$-invariant Hermitian form, with $E_{ij}^*=E_{ji}$. Put
$F=E_{10}$, $E=E_{01}$, $H=E_{00}-E_{11}$, and
\[
 W=\exp(F)\exp(-E)\exp(F).
\]
On the first two coordinates $W$ is the unitary matrix
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
For an empty product or sum below use one or zero, respectively.

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Order the coordinates as $1,2,\ldots,m-1,0$. Then $F$ becomes the
matrix unit $E_{1m}$ in one-based notation. Apply Molev's explicit
branching construction [1, Theorem 2.1, Lemma 2.6, Theorem 2.7,
Lemma 2.13]. Write $\xi_B$ for its highest vector of Levi type
$(B,c_2,\ldots,c_{m-1})$, where $\gamma_1\le B\le\gamma_0$.

For completeness, the $B$-dependent factors of the squared norm in
Molev's Proposition 2.4 are
\[
 N_B=\|\xi_B\|^2
 =K\frac{(\gamma_0-B)!}
 {\displaystyle
  \prod_{i=1}^{m-1}(B-\gamma_i+i-1)!
  \prod_{j=2}^{m-1}(B-c_j+j-1)!},
\tag{2}
\]
where $K>0$ is independent of $B$.

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 2, Exact branching input and the moment formula, equation (2), citing Molev Proposition 2.4; conventions p. 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The reviewed article gives this endpoint in equation (2) on page 2, under the conventions on page 1. The pinned PDF and TeX match the review receipt. The pinned defect ledger has no finding for this statement or for the cited Molev norm formula, so equation (2) needs no replacement. Molev's equation (2.10) and Lemma 2.6 fix the vectors by applying the ordered lowering powers to one common nonzero highest vector in the reordered coordinates (1,…,m−1,0). The Lean type uses the differential of the actual irreducible polynomial GL representation and the supplied positive unitary-invariant Hermitian form. The real part of the diagonal form value is the squared norm by Hermitian symmetry. Interlacing gives nonnegative factorial arguments, and the empty tail gives product 1 and sum 0. One positive K serves every admissible B and absorbs the scale of the common highest vector. The separate unit vector w used for the later overlap is on the B = γ₁ Levi-highest line. The owner's scope clarification in input.request identifies branching nonvanishing as an established partial result and leaves the full Foulkes positive decomposition open. Lean checked the endpoint type. An exact Lean proof of the Molev norm formula has yet to be verified. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=2 https://arxiv.org/pdf/math/0211289v2 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem BranchingSquaredNorm : ∀ (n : Nat) (γ : Fin (n + 2) → Int)
  (_ : Antitone γ) (_ : ∀ i, 0 ≤ γ i)
  (c : Fin n → Int)
  (_ : ∀ j : Fin n,
    γ (Fin.succ (Fin.succ j)) ≤ c j ∧ c j ≤ γ (Fin.castSucc (Fin.succ j))),
  let axis₀ : Fin (n + 2) := 0
  let axis₁ : Fin (n + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩
  let p : Int := γ axis₀ - γ axis₁
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let _b : Fin n → Int := fun j => γ axis₁ - c j + (Int.ofNat j.val + 2)
  let _a : Fin n → Int := fun j => _b j + s j
  ∀ (_ : 0 ≤ k) (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
    (hρ : TauCeti.IsPolynomialRep ρ) (_ : Representation.IsIrreducible ρ)
    (form : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex)
    (_ : LinearMap.IsSymm form)
    (_ : ∀ x : V, x ≠ 0 → 0 < Complex.re (form x x))
    (_ : ∀ g : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex,
      Matrix.conjTranspose (g : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) *
        (g : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) = 1 →
      ∀ x y : V, form (ρ g x) (ρ g y) = form x y),
    let D := TauCeti.IsRationalRep.differential (TauCeti.IsPolynomialRep.isRationalRep hρ)
    let unit : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
      fun i j => D (Matrix.single i j 1)
    let _F := unit axis₁ axis₀
    let _E := unit axis₀ axis₁
    let _H := unit axis₀ axis₀ - unit axis₁ axis₁
    let _W := ρ (TauCeti.transvectionWeylElement
      (show axis₁ ≠ axis₀ from fun h => Nat.one_ne_zero (congrArg Fin.val h)))
    let relabel : Fin (n + 2) → Fin (n + 2) := fun i => i + axis₁
    let e : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
      fun i j => unit (relabel i) (relabel j)
    ∀ (_ : ∀ (i j : Fin (n + 2)) (x y : V), form (unit i j x) y = form x (unit j i y))
      (ξ : V) (_ : ξ ≠ 0)
      (_ : ∀ i : Fin (n + 2), e i i ξ = (Int.cast (γ i) : Complex) • ξ)
      (_ : ∀ i j : Fin (n + 2), i < j → e i j ξ = 0),
      let last : Fin (n + 2) := Fin.last (n + 1)
      let h : Fin (n + 1) → Module.End Complex V :=
        fun i => e (Fin.castSucc i) (Fin.castSucc i) - (Nat.cast i.val : Complex) • 1
      let lowering : Fin (n + 1) → Module.End Complex V := fun i =>
        let greater := Finset.filter (fun j : Fin (n + 1) => i < j) Finset.univ
        Finset.sum (Finset.powerset greater) (fun chain =>
          let middle := List.map Fin.castSucc (Finset.sort chain (· ≤ ·))
          let rootProduct := List.prod
            (List.zipWith e (middle ++ [last]) (Fin.castSucc i :: middle))
          let cartanProduct := List.prod
            (List.map (fun j => h i - h j) (Finset.sort (greater \ chain) (· ≤ ·)))
          rootProduct * cartanProduct)
      let μ : Int → Fin (n + 1) → Int := fun B => Fin.cons B c
      let ξB : Int → V := fun B =>
        List.foldr
          (fun (i : Fin (n + 1)) v =>
            (lowering i ^ Int.toNat (γ (Fin.castSucc i) - μ B i)) v)
          ξ (List.finRange (n + 1))
      ∃ K : Real, 0 < K ∧ ∀ B : Int, γ axis₁ ≤ B → B ≤ γ axis₀ →
        ξB B ≠ 0 ∧
        (∀ i : Fin (n + 1),
          e (Fin.castSucc i) (Fin.castSucc i) (ξB B) = (Int.cast (μ B i) : Complex) • ξB B) ∧
        (∀ i j : Fin (n + 1), i < j → e (Fin.castSucc i) (Fin.castSucc j) (ξB B) = 0) ∧
        Complex.re (form (ξB B) (ξB B)) =
          K * (Nat.factorial (Int.toNat (γ axis₀ - B)) : Real) /
            (Finset.prod (Finset.univ : Finset (Fin (n + 1))) (fun i =>
              (Nat.factorial (Int.toNat (B - γ (Fin.succ i) + Int.ofNat i.val)) : Real)) *
             Finset.prod (Finset.univ : Finset (Fin n)) (fun j =>
              (Nat.factorial (Int.toNat (B - c j + Int.ofNat j.val + 1)) : Real)))
```

Immediate internal dependencies: BranchingRaisingCoefficient.

Existing repository dependencies: none.

Immediate external dependencies: GelfandTsetlinLines, GelfandTsetlinUnitBasis, WeylHermitianForm (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BranchingSquaredNorm.json), [proof](FoulkesBranching/BranchingSquaredNorm.lean), [compilation evidence](evidence/BranchingSquaredNorm-compile.json).

## BranchingStepNormRatio: Adjacent branching norm ratios and the norm of one root step

Main result; compiled and axiom-checked.

### Article

All indices for $GL_m$ are zero based. Let $\gamma_0\ge\cdots\ge
\gamma_{m-1}\ge0$ be integers, $m\ge2$, and let $V=L_\gamma$ carry a
positive $U(m)$-invariant Hermitian form, with $E_{ij}^*=E_{ji}$. Put
$F=E_{10}$, $E=E_{01}$, $H=E_{00}-E_{11}$, and
\[
 W=\exp(F)\exp(-E)\exp(F).
\]
On the first two coordinates $W$ is the unitary matrix
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
For an empty product or sum below use one or zero, respectively.

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Order the coordinates as $1,2,\ldots,m-1,0$. Then $F$ becomes the
matrix unit $E_{1m}$ in one-based notation. Apply Molev's explicit
branching construction [1, Theorem 2.1, Lemma 2.6, Theorem 2.7,
Lemma 2.13]. Write $\xi_B$ for its highest vector of Levi type
$(B,c_2,\ldots,c_{m-1})$, where $\gamma_1\le B\le\gamma_0$.

The first raising operator is $z_{1m}=E_{1m}$, and Lemma 2.13 gives
\[
 F\xi_B=A_B\xi_{B+1},\qquad
 A_B=(\gamma_0-B)\prod_{i=1}^{m-1}(B-\gamma_i+i).
\tag{1}
\]
This formula is used for $B<\gamma_0$, and $F\xi_{\gamma_0}=0$.

For completeness, the $B$-dependent factors of the squared norm in
Molev's Proposition 2.4 are
\[
 N_B=\|\xi_B\|^2
 =K\frac{(\gamma_0-B)!}
 {\displaystyle
  \prod_{i=1}^{m-1}(B-\gamma_i+i-1)!
  \prod_{j=2}^{m-1}(B-c_j+j-1)!},
\tag{2}
\]
where $K>0$ is independent of $B$.

Thus
\[
 \frac{N_{B+1}}{N_B}
 =\frac1{A_B\prod_{j=2}^{m-1}(B-c_j+j)},
\]
and (1) implies
\[
 \frac{\|F\xi_B\|^2}{\|\xi_B\|^2}
 =\frac{(\gamma_0-B)\prod_{i=1}^{m-1}(B-\gamma_i+i)}
 {\prod_{j=2}^{m-1}(B-c_j+j)}.
\tag{3}
\]

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 2, Exact branching input and the moment formula, ratio preceding equation (3) and equation (3); conventions p. 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s reviewed article gives the adjacent squared-norm ratio immediately before equation (3) and the one-step squared-norm ratio in equation (3) on page 2, under the conventions on page 1. The pinned defect report has no finding for this endpoint. Both ratios use γ₁ ≤ B < γ₀ and the same Molev-normalized family from a common nonzero highest vector in the order (1,…,m−1,0). The owner’s conventions in input.request are carried by the actual irreducible polynomial GL representation, the positive unitary-invariant Hermitian form with matrix-unit adjoints and the signed Weyl action on axes 0 and 1. The real diagonal Hermitian value is the squared norm. At rank two the tail product is 1. The Lean check verifies the endpoint type and the agreement of the vector constructions in the two prerequisites. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=2 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem BranchingStepNormRatio : ∀ (n : Nat) (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
  (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
  (hPolynomial : TauCeti.IsPolynomialRep ρ),
  Representation.IsIrreducible ρ →
  ∀ (γ : Fin (n + 2) → Int) (c : Fin n → Int),
    Antitone γ →
    (∀ i, 0 ≤ γ i) →
    (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
      c j ≥ γ (Fin.succ (Fin.succ j))) →
    let p : Int := γ 0 - γ 1
    let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
    let S : Int := Finset.sum Finset.univ s
    let k : Int := p - S
    let b : Fin n → Int := fun j =>
      γ 1 - c j + Int.ofNat (Fin.val (Fin.succ (Fin.succ j)))
    let _a : Fin n → Int := fun j => b j + s j
    0 ≤ k →
    let X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V := fun i j =>
      TauCeti.IsRationalRep.differential
        (TauCeti.IsPolynomialRep.isRationalRep hPolynomial) (Matrix.single i j 1)
    let F := X 1 0
    let _E := X 0 1
    let _H := X 0 0 - X 1 1
    let _W := ρ (TauCeti.transvectionWeylElement (A := Complex)
      (show (1 : Fin (n + 2)) ≠ 0 from Fin.succ_ne_zero (0 : Fin (n + 1))))
    ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
      (∀ x y : V, star (form y x) = form x y) →
      (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
      (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
        form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
      (∀ (i j : Fin (n + 2)) (x y : V), form (X i j x) y = form x (X j i y)) →
      let axis : Fin (n + 2) → Fin (n + 2) := Fin.lastCases 0 Fin.succ
      ∀ (top : V), top ≠ 0 →
        (∀ i : Fin (n + 2), X (axis i) (axis i) top = (γ i : Complex) • top) →
        (∀ i j : Fin (n + 2), i < j → X (axis i) (axis j) top = 0) →
        let μ : Int → Fin (n + 1) → Int := fun B => Fin.cases B c
        let shiftedDiagonal : Fin (n + 1) → Module.End Complex V := fun i =>
          X (Fin.succ i) (Fin.succ i) - (Fin.val i : Complex) • 1
        let lowering : Fin (n + 1) → Module.End Complex V := fun i =>
          Finset.sum (Finset.powerset (Finset.Ioi i)) fun intermediates =>
            let path := Finset.sort intermediates
            let complement := Finset.sort (Finset.Ioi i \ intermediates)
            let rows := List.map Fin.succ path ++ [0]
            let columns := List.map Fin.succ (i :: path)
            List.prod (List.zipWith X rows columns) *
              List.prod (List.map (fun j => shiftedDiagonal i - shiftedDiagonal j) complement)
        let ξ : Int → V := fun B =>
          (List.prod (List.ofFn fun i : Fin (n + 1) =>
            lowering i ^ Int.toNat (γ (Fin.castSucc i) - μ B i))) top
        let A : Int → Int := fun B => (γ 0 - B) *
          Finset.prod (Finset.univ : Finset (Fin (n + 1))) (fun i =>
            B - γ (Fin.succ i) + Int.ofNat (Fin.val (Fin.succ i)))
        let tailProduct : Int → Real := fun B =>
          Finset.prod (Finset.univ : Finset (Fin n)) (fun j =>
            ((B - c j + Int.ofNat (Fin.val (Fin.succ (Fin.succ j))) : Int) : Real))
        let normSq : V → Real := fun v => Complex.re (form v v)
        let N : Int → Real := fun B => normSq (ξ B)
        ∀ B : Int, γ 1 ≤ B → B < γ 0 →
          N (B + 1) / N B = 1 / ((A B : Real) * tailProduct B) ∧
          normSq (F (ξ B)) / N B = (A B : Real) / tailProduct B
```

Immediate internal dependencies: BranchingRaisingCoefficient, BranchingSquaredNorm.

Existing repository dependencies: none.

Immediate external dependencies: FactorialRecursion (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BranchingStepNormRatio.json), [proof](FoulkesBranching/BranchingStepNormRatio.lean), [compilation evidence](evidence/BranchingStepNormRatio-compile.json).

## RootStringNormMoments: Root-string squared norms and terminal vanishing

Main result; compiled and axiom-checked.

### Article

All indices for $GL_m$ are zero based. Let $\gamma_0\ge\cdots\ge
\gamma_{m-1}\ge0$ be integers, $m\ge2$, and let $V=L_\gamma$ carry a
positive $U(m)$-invariant Hermitian form, with $E_{ij}^*=E_{ji}$. Put
$F=E_{10}$, $E=E_{01}$, $H=E_{00}-E_{11}$, and
\[
 W=\exp(F)\exp(-E)\exp(F).
\]
On the first two coordinates $W$ is the unitary matrix
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
For an empty product or sum below use one or zero, respectively.

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Let $w$ be a unit vector of weight
\[
 (\gamma_0-S,\gamma_1,c_2,\ldots,c_{m-1})
\]
highest for the Levi on rows $1,\ldots,m-1$; branching gives a unique
such line. It has $H$-weight $k$.

Iterating from $B=\gamma_1$, with $\|w\|=1$, gives
\[
 n_\ell:=\|F^\ell w\|^2
 =(p)_{\underline{\ell}}\,\ell!
   \prod_{j=2}^{m-1}\frac{(a_j)^{\overline{\ell}}}{(b_j)^{\overline{\ell}}}
 \quad(0\le\ell\le p),
 \qquad F^{p+1}w=0.
\tag{4}
\]
Every displayed moment is positive. All factorials in (2) and all
factors in (1)--(4) are valid under interlacing. In particular (4)
proves every $F^bw$ in the theorem is nonzero.

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 2, Exact branching input and the moment formula, equation (4) and following paragraph; conventions p. 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s reviewed article gives equation (4) and the accompanying positivity, factorial validity and nonvanishing assertions on page 2, with the conventions on page 1. The pinned defect ledger has no finding for this endpoint. The owner’s input.request specifies the actual irreducible polynomial GL module, its positive unitary-invariant Hermitian form and matrix-unit adjoints, the normalized Levi-highest vector, and the signed Weyl action on zero-based axes 0 and 1. The weight and highest-vector conditions specify a unit vector on the line described by InitialLeviHighestLine. The translation uses m = n + 2, so at rank two the tail sum is zero and the tail products are one. The real diagonal Hermitian value is the squared norm. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=2 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem RootStringNormMoments : ∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j))) →
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + (Int.ofNat j.val + 2)
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  ∀ (w : V),
  form w w = 1 →
  w ∈ TauCeti.weightSpace ρ μ →
  (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
  let rise : Int → Nat → Real :=
    fun x ℓ => Polynomial.eval (x : Real) (RisingFactorial Real ℓ)
  let moment : Nat → Real := fun ℓ =>
    Complex.re (form ((F ^ ℓ) w) ((F ^ ℓ) w))
  (∀ ℓ : Nat, Int.ofNat ℓ ≤ p →
    moment ℓ =
      (Nat.descFactorial (Int.toNat p) ℓ : Real) * (Nat.factorial ℓ : Real) *
        Finset.prod Finset.univ (fun j : Fin n => rise (a j) ℓ / rise (b j) ℓ) ∧
    0 < moment ℓ ∧
    ∀ j : Fin n, 0 < rise (a j) ℓ ∧ 0 < rise (b j) ℓ) ∧
  (F ^ (Int.toNat p + 1)) w = 0 ∧
  (∀ r t : Nat, Int.ofNat r + Int.ofNat t ≤ k → (F ^ r) w ≠ 0) ∧
  (∀ B : Int, γ 1 ≤ B → B ≤ γ 0 →
    0 ≤ γ 0 - B ∧
    (∀ i : Fin (n + 1), 0 ≤ B - γ (Fin.succ i) + Int.ofNat i.val) ∧
    (∀ j : Fin n, 0 ≤ B - c j + (Int.ofNat j.val + 1))) ∧
  (∀ j : Fin n,
    2 ≤ Int.ofNat j.val + 2 ∧ Int.ofNat j.val + 2 ≤ b j ∧
      a j = γ 1 - γ (Fin.succ (Fin.succ j)) + (Int.ofNat j.val + 2)) ∧
  H w = (k : Complex) • w ∧
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
```

Immediate internal dependencies: InitialLeviHighestLine, BranchingRaisingCoefficient, BranchingStepNormRatio, RisingFactorial.

Existing repository dependencies: none.

Immediate external dependencies: RootMomentRecursions, RisingFactorialSplit, BranchingPermutedRoots, BranchingPermutedWeight, WeylWeightDifferential, BranchingDifferentialIrreducibility, BranchingLieHighestFromGroup, BranchingIdentityLieAction, BranchingIntegralWeightDecomposition, RootMomentRisingEvaluation, RootMomentFallingPositivity (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RootStringNormMoments.json), [proof](FoulkesBranching/RootStringNormMoments.lean), [compilation evidence](evidence/RootStringNormMoments-compile.json).

## SuTwoMomentIdentity: Lemma 2. An SU(2) moment identity

Main result; compiled and axiom-checked.

### Article

\[
 W=\exp(F)\exp(-E)\exp(F).
\]

In a finite-dimensional $\mathfrak{sl}_2(\mathbb C)$-module equipped with an
$SU(2)$-invariant positive Hermitian form and $E^*=F$, let $v$ have
integral $H$-weight $k\ge0$. Define the finite
polynomial
\[
 G_v(z)=\sum_{\ell\ge0}\frac{\|F^\ell v\|^2}{(\ell!)^2}z^\ell.
\]
Then
\[
 \langle Wv,F^kv\rangle=G_v^{(k)}(-1).
\]

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 3, Lemma 2 (moment); Weyl operator convention p. 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s reviewed article gives Lemma 2 on page 3 and fixes the signed Weyl word on page 1. The pinned PDF and TeX agree. All nine findings in the pinned defect report concern other results. The owner’s input.request identifies branching nonvanishing as an established partial result in the open Foulkes positive decomposition problem and explicitly preserves the actual Weyl action. The Lean type uses the standard matrix units and the positive Hermitian inner product for the compatible SU(2) action. It sums through dim V − 1 because all higher powers of the lowering operator vanish. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem SuTwoMomentIdentity : let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
let SU := Matrix.specialUnitaryGroup (Fin 2) Complex
∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace Complex V]
  [LieRingModule L V] [LieModule Complex L V] [Module.Finite Complex V],
  let D := LieModule.toEnd Complex L V
  let E := D (TauCeti.slFinTwoBasis Complex 0)
  let F := D (TauCeti.slFinTwoBasis Complex 1)
  let H := D (TauCeti.slFinTwoBasis Complex 2)
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let W : Module.End Complex V :=
    IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
  ∀ (ρ : Representation Complex SU V),
    (∀ (A : L) (g : Real → SU), g 0 = 1 →
      (∀ i j : Fin 2, HasDerivAt (fun t => (g t).val i j) (A.val i j) 0) →
      ∀ x : V, HasDerivAt (fun t => ρ (g t) x) (D A x) 0) →
    (∀ (g : SU) (x y : V), Inner.inner Complex (ρ g x) (ρ g y) = Inner.inner Complex x y) →
    (∀ x y : V, Inner.inner Complex (E x) y = Inner.inner Complex x (F y)) →
    ∀ (k : Nat) (v : V), H v = (k : Complex) • v →
    let G : Polynomial Complex :=
      Finset.sum (Finset.range (Module.finrank Complex V)) (fun ℓ =>
        Polynomial.C ((Complex.ofReal (‖(F ^ ℓ) v‖ ^ 2)) / (Nat.factorial ℓ : Complex) ^ 2) *
          Polynomial.X ^ ℓ)
    Inner.inner Complex (W v) ((F ^ k) v) =
      Polynomial.eval (-1) (Nat.iterate Polynomial.derivative k G)
```

Immediate internal dependencies: FiniteDimensionalSlTwoRepresentations, IrreducibleSuTwoMomentsAndOverlap, IrreducibleSuTwoMomentPolynomial.

Existing repository dependencies: none.

Immediate external dependencies: OrthogonalComplement, PolynomialDerivativeSum, PolynomialDerivativeLeibniz, LieSubmoduleAtomIrreducible, SlTwoStandardWeights, SlTwoStandardBasisBracket, SuTwoMomentBinomialFactorials (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SuTwoMomentIdentity.json), [proof](FoulkesBranching/SuTwoMomentIdentity.lean), [compilation evidence](evidence/SuTwoMomentIdentity-compile.json).

## IrreducibleSuTwoMomentsAndOverlap: Squared norms and Weyl overlap in a symmetric-power component

Main result; compiled and axiom-checked.

### Article

\[
 W=\exp(F)\exp(-E)\exp(F).
\]

In a finite-dimensional $\mathfrak{sl}_2(\mathbb C)$-module equipped with an
$SU(2)$-invariant positive Hermitian form and $E^*=F$, let $v$ have
integral $H$-weight $k\ge0$.

Decompose orthogonally into irreducible $SU(2)$ modules. A weight-$k$
component lies in a copy of $\operatorname{Sym}^{k+2r}\mathbb C^2$, $r\ge0$,
and is a multiple of $u=x_0^{k+r}x_1^r$. Multiplicities cause no change,
since the operators act trivially on the multiplicity factors. Directly,
\[
 \frac{\|F^\ell u\|^2}{\|u\|^2}
 =(k+r)_{\underline{\ell}}\,(r+1)^{\overline{\ell}},
 \qquad
 \frac{\langle Wu,F^ku\rangle}{\|u\|^2}
 =(-1)^r\frac{(k+r)!}{r!}.
\]

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 3, proof of Lemma 2, symmetric-power component formulas; Weyl operator convention p. 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The source is the two symmetric-power component formulas in the proof of Lemma 2 on page 3 of Ian Xiao’s note, with the Weyl convention on page 1. The pinned defect report was accessible and contains no finding or correction for this result. The type uses a positive complex inner product preserved by the SU(2) action whose differential is the given Lie action. It identifies a nonzero weight component inside an actual irreducible Lie submodule by the degree and index of its monomial, and gives both ratios with the signed Weyl product on the ambient space. The owner’s request preserves that actual action and treats branching nonvanishing as an established partial result while the full Foulkes positive decomposition remains unresolved. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3 [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem IrreducibleSuTwoMomentsAndOverlap : let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
let SU := Matrix.specialUnitaryGroup (Fin 2) Complex
∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace Complex V]
  [LieRingModule L V] [LieModule Complex L V] [FiniteDimensional Complex V],
  let D := LieModule.toEnd Complex L V
  let E := D (TauCeti.slFinTwoBasis Complex 0)
  let F := D (TauCeti.slFinTwoBasis Complex 1)
  let H := D (TauCeti.slFinTwoBasis Complex 2)
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let W : Module.End Complex V := IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
  ∀ (ρ : SU →* Module.End Complex V),
    (∀ (X : L) (g : Real → SU), g 0 = 1 →
      (∀ i j : Fin 2, HasDerivAt (fun t => (g t).val i j) (X.val i j) 0) →
      ∀ x : V, HasDerivAt (fun t => ρ (g t) x) (D X x) 0) →
    (∀ (g : SU) (x y : V),
      Inner.inner Complex (ρ g x) (ρ g y) = Inner.inner Complex x y) →
    (∀ x y : V, Inner.inner Complex (E x) y = Inner.inner Complex x (F y)) →
    ∀ (S : LieSubmodule Complex L V), LieModule.IsIrreducible Complex L S →
      ∀ (k : Nat) (v : S), v ≠ 0 → H (v : V) = (k : Complex) • (v : V) →
        ∃ (r : Nat) (e : LieModuleEquiv Complex L (TauCeti.Sl2Std Complex (k + 2 * r)) S)
          (c : Complex),
          let u : V := (e (TauCeti.Sl2Std.basis Complex (k + 2 * r)
            ⟨r, by omega⟩) : S)
          (v : V) = c • u ∧
          (∀ ℓ : Nat, ‖(F ^ ℓ) u‖ ^ 2 / ‖u‖ ^ 2 =
            (Nat.descFactorial (k + r) ℓ : Real) *
              Polynomial.eval ((r + 1 : Nat) : Real) (RisingFactorial Real ℓ)) ∧
          Inner.inner Complex (W u) ((F ^ k) u) / Complex.ofReal (‖u‖ ^ 2) =
            (-1 : Complex) ^ r * ((Nat.factorial (k + r) : Complex) / (Nat.factorial r : Complex))
```

Immediate internal dependencies: FiniteDimensionalSlTwoRepresentations, RisingFactorial.

Existing repository dependencies: none.

Immediate external dependencies: SlTwoStandardRootActions, SlTwoStandardWeyl, RootMomentRecursions, SlTwoStandardClassification, SlTwoStandardWeights, SlTwoStandardLieBasisActions, SlTwoStandardRootNilpotence, PochhammerPolynomial, FallingFactorialCancellation, NilpotentExponentialFiniteExpansion, DescendingFactorialBinomialCoefficient (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/IrreducibleSuTwoMomentsAndOverlap.json), [proof](FoulkesBranching/IrreducibleSuTwoMomentsAndOverlap.lean), [compilation evidence](evidence/IrreducibleSuTwoMomentsAndOverlap-compile.json).

## IrreducibleSuTwoMomentPolynomial: Binomial expansion of the irreducible moment polynomial

Main result; compiled and axiom-checked.

### Article

In a finite-dimensional $\mathfrak{sl}_2(\mathbb C)$-module equipped with an
$SU(2)$-invariant positive Hermitian form and $E^*=F$, let $v$ have
integral $H$-weight $k\ge0$.

Decompose orthogonally into irreducible $SU(2)$ modules. A weight-$k$
component lies in a copy of $\operatorname{Sym}^{k+2r}\mathbb C^2$, $r\ge0$,
and is a multiple of $u=x_0^{k+r}x_1^r$.

The normalized moment polynomial is
\[
 \sum_\ell {k+r\choose\ell}{r+\ell\choose\ell}z^\ell
 =\sum_{t=0}^r{k+r\choose t}{r\choose t}
                   z^t(1+z)^{k+r-t}.
\]
To verify the equality, compare the coefficient of $z^\ell$ and use
$\sum_t{\ell\choose t}{r\choose t}={r+\ell\choose\ell}$.

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 3, proof of Lemma 2, normalized moment polynomial and coefficient identity](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, A root-string moment proof of branching nonvanishing, p. 3, displayed normalized moment polynomial in the proof of Lemma 2. The pinned PDF and TeX agree, and the pinned defect report has no finding for this statement. The owner identifies branching nonvanishing as an established partial result and calls for preserving the actual representation data. The Lean type retains the compatible SU(2) action and the positive invariant Hermitian form with E* = F. It identifies the chosen component through the standard symmetric-power action and its zero-based monomial with k + r factors on axis 0 and r factors on axis 1. The left sum stops at k + r because all later binomial coefficients vanish. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3 [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem IrreducibleSuTwoMomentPolynomial : let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
let SU := Matrix.specialUnitaryGroup (Fin 2) Complex
let toGL : SU →* Matrix.GeneralLinearGroup (Fin 2) Complex :=
  Unitary.toUnits.comp (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)
∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace Complex V]
  [Module.Finite Complex V] [LieRingModule L V] [LieModule Complex L V]
  (ρ : Representation Complex SU V),
  letI : NormedSpace Real V := NormedSpace.restrictScalars Real Complex V
  let D := LieModule.toEnd Complex L V
  (∀ (A : L), Matrix.conjTranspose (A : Matrix (Fin 2) (Fin 2) Complex) =
      -(A : Matrix (Fin 2) (Fin 2) Complex) →
    ∀ (g : Real → SU),
      (∀ t : Real, (g t : Matrix (Fin 2) (Fin 2) Complex) =
        NormedSpace.exp ((t : Complex) • (A : Matrix (Fin 2) (Fin 2) Complex))) →
      ∀ x : V, HasDerivAt (fun t : Real => ρ (g t) x) (D A x) 0) →
  let E := D (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 Fin.zero_ne_one 1)
  let F := D (LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (Ne.symm Fin.zero_ne_one) 1)
  let H := D (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)
  ∀ (B : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex),
    (∀ x y : V, B y x = star (B x y)) →
    (∀ x : V, x ≠ 0 → 0 < Complex.re (B x x)) →
    (∀ (g : SU) (x y : V), B (ρ g x) (ρ g y) = B x y) →
    (∀ x y : V, B (E x) y = B x (F y)) →
    ∀ (k : Nat) (v : V), H v = (k : Complex) • v →
    ∀ (r : Nat),
      let d := k + 2 * r
      let σ := (TauCeti.symPowerRep Complex 2 d).comp toGL
      let u := SymmetricPower.tprod Complex (fun i : Fin d =>
        Pi.basisFun Complex (Fin 2) (if i.val < k + r then 0 else 1))
      ∀ (ι : Representation.IntertwiningMap σ ρ), Function.Injective ι →
      ∀ (a : Complex),
        (∀ y : SymmetricPower Complex (Fin d) (Fin 2 → Complex),
          B (v - a • ι u) (ι y) = 0) →
        let z : Polynomial Complex := Polynomial.X
        let normalizedMomentPolynomial :=
          Finset.sum (Finset.range (k + r + 1)) (fun ℓ =>
            Polynomial.C (((Nat.choose (k + r) ℓ : Complex) *
              (Nat.choose (r + ℓ) ℓ : Complex))) * z ^ ℓ)
        normalizedMomentPolynomial =
          Finset.sum (Finset.range (r + 1)) (fun t =>
            Polynomial.C (((Nat.choose (k + r) t : Complex) *
              (Nat.choose r t : Complex))) * z ^ t * (1 + z) ^ (k + r - t))
```

Immediate internal dependencies: VandermondeIdentity.

Existing repository dependencies: none.

Immediate external dependencies: PolynomialCoeffShiftByXPow, PolynomialCoeffOneAddXPow, NatChooseNestedProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/IrreducibleSuTwoMomentPolynomial.json), [proof](FoulkesBranching/IrreducibleSuTwoMomentPolynomial.lean), [compilation evidence](evidence/IrreducibleSuTwoMomentPolynomial-compile.json).

## BranchingMomentDerivative: Derivative of the branching moment polynomial at minus one

Main result; compiled and axiom-checked.

### Article

All indices for $GL_m$ are zero based. Let $\gamma_0\ge\cdots\ge
\gamma_{m-1}\ge0$ be integers, $m\ge2$, and let $V=L_\gamma$ carry a
positive $U(m)$-invariant Hermitian form, with $E_{ij}^*=E_{ji}$. Put
$F=E_{10}$, $E=E_{01}$, $H=E_{00}-E_{11}$, and
\[
 W=\exp(F)\exp(-E)\exp(F).
\]
On the first two coordinates $W$ is the unitary matrix
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
For an empty product or sum below use one or zero, respectively.

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Let $w$ be a unit vector of weight
\[
 (\gamma_0-S,\gamma_1,c_2,\ldots,c_{m-1})
\]
highest for the Levi on rows $1,\ldots,m-1$; branching gives a unique
such line. It has $H$-weight $k$.

\[
 G_v(z)=\sum_{\ell\ge0}\frac{\|F^\ell v\|^2}{(\ell!)^2}z^\ell.
\]

Apply Lemma 2 to $w$ and use (4). Differentiating $k$ times
and using $p-k=S$ gives
\[
 G_w^{(k)}(-1)
 =(p)_{\underline{k}}\prod_j\frac{(a_j)^{\overline{k}}}{(b_j)^{\overline{k}}}
   \sum_{\ell=0}^S(-1)^\ell{S\choose\ell}
         \prod_j\frac{(a_j+k)^{\overline{\ell}}}{(b_j+k)^{\overline{\ell}}}.
\tag{5}
\]

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 3, Endpoint evaluation by a finite difference, equation (5), with Lemma 2 and equation (4) on p. 2; conventions p. 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s reviewed article states this identity in equation (5) on page 3, under the page 1 conventions. The pinned PDF and its TeX agree, and the pinned defect ledger has no finding for this endpoint. Under the owner’s conventions in input.request, the module is the actual irreducible polynomial GL representation of highest weight γ, the positive Hermitian form is unitary-invariant with adjoint matrix units, and w is a unit vector of the stated weight on the Levi-highest line. The signed Weyl convention is the actual group action on axes 0 and 1 given by the three transvections, with first row (0, −1) and second row (1, 0) in the two-axis block. The moment polynomial uses the Hermitian squared norms of actual powers of F. The sum through p uses the article’s terminal vanishing at p + 1, recorded in RootStringNormMoments. Interlacing and k ≥ 0 make the natural-number casts of p, S, k and the rising factorial bases exact. Taking m = n + 2 makes Fin n index precisely the tail, with sum zero and product one at rank two. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem BranchingMomentDerivative : ∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let _H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let _W := ρ gW
  let _weylWord := IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j))) →
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + (Int.ofNat j.val + 2)
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  ∀ (w : V),
  form w w = 1 →
  w ∈ TauCeti.weightSpace ρ μ →
  (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
  let K := Int.toNat k
  let P := Int.toNat p
  let T := Int.toNat S
  let rise : Int → Nat → Complex :=
    fun x ℓ => (Nat.ascFactorial (Int.toNat x) ℓ : Complex)
  let normSq : V → Real := fun v => Complex.re (form v v)
  let G : Polynomial Complex :=
    Finset.sum (Finset.range (P + 1)) (fun ℓ =>
      Polynomial.C (Complex.ofReal (normSq ((F ^ ℓ) w)) / (Nat.factorial ℓ : Complex) ^ 2) *
        Polynomial.X ^ ℓ)
  Polynomial.eval (-1) (Nat.iterate Polynomial.derivative K G) =
    (Nat.descFactorial P K : Complex) *
      Finset.prod Finset.univ (fun j : Fin n => rise (a j) K / rise (b j) K) *
      Finset.sum (Finset.range (T + 1)) (fun ℓ =>
        (-1 : Complex) ^ ℓ * (Nat.choose T ℓ : Complex) *
          Finset.prod Finset.univ (fun j : Fin n =>
            rise (a j + k) ℓ / rise (b j + k) ℓ))
```

Immediate internal dependencies: RootStringNormMoments.

Existing repository dependencies: none.

Immediate external dependencies: PolynomialDerivativeSum, RootMomentRecursions, RisingFactorialSplit, PochhammerPolynomial, DescendingFactorialBinomialCoefficient, NatChooseNestedProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BranchingMomentDerivative.json), [proof](FoulkesBranching/BranchingMomentDerivative.lean), [compilation evidence](evidence/BranchingMomentDerivative-compile.json).

## RisingFactorialRatioPolynomial: Shifted rising-factorial ratio and its product's leading coefficient

Main result; compiled and axiom-checked.

### Article

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Since $a_j=b_j+s_j$,
\[
 \frac{(a_j+k)^{\overline{\ell}}}{(b_j+k)^{\overline{\ell}}}
 =\frac{(b_j+k+\ell)^{\overline{s_j}}}{(b_j+k)^{\overline{s_j}}}.
\]
The product in (5) is a polynomial in $\ell$ of degree $S$, with
leading coefficient $1/\prod_j(b_j+k)^{\overline{s_j}}$.

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 3, Endpoint evaluation by a finite difference, display and degree statement after equation (5); conventions p. 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s reviewed article supplies the ratio identity, exact polynomial degree, and leading coefficient immediately after equation (5) on page 3, with conventions from page 1. The pinned defect report has no finding for this endpoint. The Lean statement uses complex coefficients and the zero-based tail 2 through m − 1, represented by Fin n for m = n + 2. At rank two the empty sum is zero and the empty products are one. The owner identifies the branching theorem as an established partial result in the unresolved Foulkes positive decomposition problem. The shared-slot Lean check elaborated this statement using the registered definition of RisingFactorial. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem RisingFactorialRatioPolynomial : ∀ (n : Nat) (γ : Fin (n + 2) → Int) (c : Fin n → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
    c j ≥ γ (Fin.succ (Fin.succ j))) →
  let index : Fin n → Int := fun j => Int.ofNat (Fin.val (Fin.succ (Fin.succ j)))
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + index j
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let base : Fin n → Nat := fun j => Int.toNat (b j + k)
  let D : Fin n → Complex := fun j => (Nat.ascFactorial (base j) (Int.toNat (s j)) : Complex)
  let ratio : Fin n → Nat → Complex := fun j ℓ =>
    (Nat.ascFactorial (Int.toNat (a j + k)) ℓ : Complex) /
      (Nat.ascFactorial (base j) ℓ : Complex)
  let Q : Polynomial Complex :=
    Polynomial.C (1 / Finset.prod Finset.univ D) *
      Finset.prod Finset.univ (fun j =>
        Polynomial.comp (RisingFactorial Complex (Int.toNat (s j)))
          (Polynomial.X + Polynomial.C (base j : Complex)))
  (∀ j : Fin n, 2 ≤ index j ∧ index j ≤ b j ∧
    a j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j) ∧
  (∀ (j : Fin n) (ℓ : Nat),
    ratio j ℓ = (Nat.ascFactorial (base j + ℓ) (Int.toNat (s j)) : Complex) / D j) ∧
  (∀ ℓ : Nat, Polynomial.eval (ℓ : Complex) Q =
    Finset.prod Finset.univ (fun j => ratio j ℓ)) ∧
  Polynomial.degree Q = (Int.toNat S : WithBot Nat) ∧
  Polynomial.leadingCoeff Q = 1 / Finset.prod Finset.univ D
```

Immediate internal dependencies: RisingFactorial.

Existing repository dependencies: none.

Immediate external dependencies: RisingFactorialSplit, PochhammerPolynomial, PolynomialShiftDegree, PolynomialMonicShift (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RisingFactorialRatioPolynomial.json), [proof](FoulkesBranching/RisingFactorialRatioPolynomial.lean), [compilation evidence](evidence/RisingFactorialRatioPolynomial-compile.json).

## PolynomialFiniteDifferenceIdentity: Alternating finite difference of a polynomial of degree at most S

Main result; compiled and axiom-checked.

### Article

The elementary finite-difference identity
\[
 \sum_{\ell=0}^S(-1)^\ell{S\choose\ell}Q(\ell)
 =(-1)^SS![\ell^S]Q(\ell)
 \quad(\deg Q\le S)
\]
therefore evaluates the sum.

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 3, Endpoint evaluation by a finite difference, unnumbered finite-difference identity between equations (5) and (6)](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, A root-string moment proof of branching nonvanishing, p. 3, unnumbered finite-difference identity between equations (5) and (6). The pinned defect report contains no finding for this identity. The Lean statement was checked over Complex and includes both endpoints of the sum and the zero polynomial. The owner identifies branching nonvanishing as an established partial result and the full Foulkes positive decomposition as unresolved. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3 [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem PolynomialFiniteDifferenceIdentity : ∀ (S : Nat) (Q : Polynomial Complex), Polynomial.degree Q ≤ (S : WithBot Nat) → Finset.sum (Finset.range (S + 1)) (fun ℓ => (-1 : Complex) ^ ℓ * (Nat.choose S ℓ : Complex) * Polynomial.eval (ℓ : Complex) Q) = (-1 : Complex) ^ S * (Nat.factorial S : Complex) * AddMonoidAlgebra.coeff Q S
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: ForwardDifferenceExpansion (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/PolynomialFiniteDifferenceIdentity.json), [proof](FoulkesBranching/PolynomialFiniteDifferenceIdentity.lean), [compilation evidence](evidence/PolynomialFiniteDifferenceIdentity-compile.json).

## InitialWeylRootPowerOverlap: Signed nonzero factorial overlap for the starting highest vector

Main result; compiled and axiom-checked.

### Article

All indices for $GL_m$ are zero based. Let $\gamma_0\ge\cdots\ge
\gamma_{m-1}\ge0$ be integers, $m\ge2$, and let $V=L_\gamma$ carry a
positive $U(m)$-invariant Hermitian form, with $E_{ij}^*=E_{ji}$. Put
$F=E_{10}$, $E=E_{01}$, $H=E_{00}-E_{11}$, and
\[
 W=\exp(F)\exp(-E)\exp(F).
\]
On the first two coordinates $W$ is the unitary matrix
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
For an empty product or sum below use one or zero, respectively.

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Let $w$ be a unit vector of weight
\[
 (\gamma_0-S,\gamma_1,c_2,\ldots,c_{m-1})
\]
highest for the Levi on rows $1,\ldots,m-1$; branching gives a unique
such line. It has $H$-weight $k$.

\[
 \langle Ww,F^kw\rangle
 =(-1)^S\frac{p!}{\prod_j(b_j)^{\overline{s_j}}}.
\tag{6}
\]
All denominators are positive, so this is nonzero.

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 3, Endpoint evaluation by a finite difference, equation (6) and the sentence following it; conventions p. 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s reviewed article, A root-string moment proof of branching nonvanishing, gives equation (6) and its nonvanishing assertion on page 3 under the conventions on page 1. The pinned PDF and TeX agree, and the pinned defect ledger has no finding for equation (6). The owner’s input.request clarifies that this is an established partial result in the open Foulkes positive decomposition problem and requires the actual irreducible polynomial GL action, its adjoint matrix units, the signed Weyl action on axes 0 and 1, and the unit Hermitian normalization. The starting line’s existence and uniqueness are recorded in InitialLeviHighestLine. Equation (6) applies to every unit vector of the specified weight annihilated by the positive root operators on rows 1 through m − 1. With m = n + 2, Fin n indexes the tail and gives sum zero and product one at rank two. Dominance, interlacing, and k ≥ 0 justify the natural-number arguments of the powers and factorials. The type elaborated in the shared Lean compilation slot. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=3 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem InitialWeylRootPowerOverlap : ∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
    c j ≥ γ (Fin.succ (Fin.succ j))) →
  let index : Fin n → Int := fun j => Int.ofNat (Fin.val j) + 2
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + index j
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  let denom : Fin n → Nat := fun j => Nat.ascFactorial (Int.toNat (b j)) (Int.toNat (s j))
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n, 2 ≤ index j ∧ index j ≤ b j ∧
    a j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j ∧ 0 < denom j) ∧
  ∀ (w : V),
    form w w = 1 →
    w ∈ TauCeti.weightSpace ρ μ →
    (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
    let overlap : Complex := form (W w) ((F ^ Int.toNat k) w)
    H w = (k : Complex) • w ∧
      overlap = (-1 : Complex) ^ Int.toNat S * (Nat.factorial (Int.toNat p) : Complex) /
        Finset.prod Finset.univ (fun j : Fin n => (denom j : Complex)) ∧
      overlap ≠ 0
```

Immediate internal dependencies: SuTwoMomentIdentity, BranchingMomentDerivative, RisingFactorialRatioPolynomial, PolynomialFiniteDifferenceIdentity, RootStringNormMoments.

Existing repository dependencies: none.

Immediate external dependencies: FallingFactorialCancellation, RisingFactorialSplit, FirstAxisWeylWord, WeylDifferential, MatrixTangentExponential, ComoduleOperatorExponential, ExponentialUnitCoercion, TauCetiFirstTwoAxesEmbedding, SlTwoStandardDiagonalBasisElement, FiniteDimensionalPowerKernelBound (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/InitialWeylRootPowerOverlap.json), [proof](FoulkesBranching/InitialWeylRootPowerOverlap.lean), [compilation evidence](evidence/InitialWeylRootPowerOverlap-compile.json).

## RootPowerLeviHighestVectors: Highest vectors and weights for the two Levis

Main result; compiled and axiom-checked.

### Article

All indices for $GL_m$ are zero based. Let $\gamma_0\ge\cdots\ge
\gamma_{m-1}\ge0$ be integers, $m\ge2$, and let $V=L_\gamma$ carry a
positive $U(m)$-invariant Hermitian form, with $E_{ij}^*=E_{ji}$. Put
$F=E_{10}$, $E=E_{01}$, $H=E_{00}-E_{11}$, and
\[
 W=\exp(F)\exp(-E)\exp(F).
\]
On the first two coordinates $W$ is the unitary matrix
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
For an empty product or sum below use one or zero, respectively.

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Let $w$ be a unit vector of weight
\[
 (\gamma_0-S,\gamma_1,c_2,\ldots,c_{m-1})
\]
highest for the Levi on rows $1,\ldots,m-1$; branching gives a unique
such line. It has $H$-weight $k$.

For integers $b,d\ge0$ with $b+d\le k$, put
\[
 h=k-b-d,\qquad v_b=F^bw,\qquad z_d=WF^dw.
\]
These are nonzero highest vectors for the Levis omitting row $0$ and
row $1$, of respective weights
\[
 (\gamma_0-S-b,\gamma_1+b,c_2,\ldots),\qquad
 (\gamma_1+d,\gamma_0-S-d,c_2,\ldots).
\]

$F$ commutes with all positive root operators of the Levi omitting $0$,
so each $F^bw$ has the claimed highest property and weight.
$W$ conjugates this Levi to the one omitting $1$, preserving its highest
conditions up to harmless root-vector signs, and swaps the first two
weights. Thus $WF^dw$ is the target highest vector.

[Ian Xiao, A root-string moment proof of branching nonvanishing, pp. 1–2, highest-vector assertion of Theorem 1 and p. 4, Finish the changed-Levi statement](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s reviewed article gives the two nonzero Levi-highest vectors and their ambient weights in Theorem 1, pp. 1–2, with the setup on p. 1 and the changed-Levi argument on p. 4. The pinned PDF and TeX agree, and the pinned defect report has no entry for this endpoint. The owner’s input.request confirms the actual irreducible polynomial GL module, the positive unitary-invariant Hermitian form with matrix-unit adjoints, the normalized highest vector, and the signed Weyl operator on zero-based axes 0 and 1. Writing m = n + 2 preserves the rank-two empty tail. The input vector is any unit vector of the specified weight on the line supplied by InitialLeviHighestLine. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=4 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem RootPowerLeviHighestVectors : ∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (B : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, B y x = star (B x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (B x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    B (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = B x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), B (dE i j x) y = B x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
    c j ≥ γ (Fin.succ (Fin.succ j))) →
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let bTail : Fin n → Int := fun j => γ 1 - c j + (Int.ofNat j.val + 2)
  let aTail : Fin n → Int := fun j => bTail j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n,
    2 ≤ Int.ofNat j.val + 2 ∧ Int.ofNat j.val + 2 ≤ bTail j ∧
      aTail j = γ 1 - γ (Fin.succ (Fin.succ j)) + (Int.ofNat j.val + 2)) ∧
  ∀ (w : V),
    B w w = 1 →
    w ∈ TauCeti.weightSpace ρ μ →
    (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
    H w = (k : Complex) • w ∧
    ∀ (b d : Nat),
      Int.ofNat b + Int.ofNat d ≤ k →
      let _h : Int := k - Int.ofNat b - Int.ofNat d
      let v_b := (F ^ b) w
      let z_d := W ((F ^ d) w)
      let μ_b : Fin (n + 2) → Int :=
        Fin.cons (γ 0 - S - Int.ofNat b) (Fin.cons (γ 1 + Int.ofNat b) c)
      let ν_d : Fin (n + 2) → Int :=
        Fin.cons (γ 1 + Int.ofNat d) (Fin.cons (γ 0 - S - Int.ofNat d) c)
      (v_b ≠ 0 ∧ v_b ∈ TauCeti.weightSpace ρ μ_b ∧
        ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j v_b = 0) ∧
      (z_d ≠ 0 ∧ z_d ∈ TauCeti.weightSpace ρ ν_d ∧
        ∀ i j : Fin (n + 2), i ≠ 1 → j ≠ 1 → i < j → dE i j z_d = 0)
```

Immediate internal dependencies: InitialLeviHighestLine, RootStringNormMoments.

Existing repository dependencies: none.

Immediate external dependencies: MatrixUnitProducts, FirstAxisWeylWord, WeylTorusSwap, WeylLeviRootTransport, WeylWeightDifferential, BranchingPermutedWeight, BranchingFiniteRootExponential, RootPowerTransvectionCoefficientWeight, RootPowerDisjointWeylCommutation (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RootPowerLeviHighestVectors.json), [proof](FoulkesBranching/RootPowerLeviHighestVectors.lean), [compilation evidence](evidence/RootPowerLeviHighestVectors-compile.json).

## WeylRootPowerOverlapTransfer: Weyl conjugation and signed adjoint transfer of root powers

Main result; compiled and axiom-checked.

### Article

All indices for $GL_m$ are zero based. Let $\gamma_0\ge\cdots\ge
\gamma_{m-1}\ge0$ be integers, $m\ge2$, and let $V=L_\gamma$ carry a
positive $U(m)$-invariant Hermitian form, with $E_{ij}^*=E_{ji}$. Put
$F=E_{10}$, $E=E_{01}$, $H=E_{00}-E_{11}$, and
\[
 W=\exp(F)\exp(-E)\exp(F).
\]
On the first two coordinates $W$ is the unitary matrix
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
For an empty product or sum below use one or zero, respectively.

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Let $w$ be a unit vector of weight
\[
 (\gamma_0-S,\gamma_1,c_2,\ldots,c_{m-1})
\]
highest for the Levi on rows $1,\ldots,m-1$; branching gives a unique
such line. It has $H$-weight $k$.

For integers $b,d\ge0$ with $b+d\le k$, put
\[
 h=k-b-d,\qquad v_b=F^bw,\qquad z_d=WF^dw.
\]

Also
$WF^d=(-E)^dW$ and $E^*=F$, whence
\[
 \langle WF^dw,F^{k-d}w\rangle
 =(-1)^d\langle Ww,F^kw\rangle.
\]

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 4, Finish the changed-Levi statement, unnumbered overlap identity; hypotheses pp. 1–2](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s reviewed article gives the Weyl conjugation and signed adjoint-transfer identity on page 4, under the setup on page 1. The pinned PDF matches the reviewed version receipt, and the pinned defect ledger contains no entry for this result. The type uses the action of the lower–upper–lower transvection word on zero-based axes 0 and 1 for the article’s Weyl operator, with matrix units acting through the differential of the irreducible polynomial representation. Writing m = n + 2 preserves the rank-two empty tail, and the specified weight determines the H-eigenvalue k. The owner’s clarification in input.request identifies branching nonvanishing as an established partial result within the open Foulkes positive-decomposition problem. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=4 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem WeylRootPowerOverlapTransfer : ∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
    (hpoly : TauCeti.IsPolynomialRep ρ),
    Representation.IsIrreducible ρ →
    (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
      ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
        ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
    ∀ (B : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
      (∀ x y : V, B y x = star (B x y)) →
      (∀ x : V, x ≠ 0 → 0 < Complex.re (B x x)) →
      (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
        B (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = B x y) →
      let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
        fun i j => TauCeti.IsRationalRep.differential
          (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
      (∀ (i j : Fin (n + 2)) (x y : V), B (dE i j x) y = B x (dE j i y)) →
      let F := dE 1 0
      let E := dE 0 1
      let _H := dE 0 0 - dE 1 1
      let W := ρ (TauCeti.transvectionWeylElement
        (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one))
      ∀ (c : Fin n → Int),
        (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
          c j ≥ γ (Fin.succ (Fin.succ j))) →
        let p := γ 0 - γ 1
        let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
        let S := Finset.sum Finset.univ s
        let k := p - S
        let bTail : Fin n → Int := fun j => γ 1 - c j + (Int.ofNat j.val + 2)
        let _aTail : Fin n → Int := fun j => bTail j + s j
        0 ≤ k →
        let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
        ∀ (w : V),
          B w w = 1 →
          w ∈ TauCeti.weightSpace ρ μ →
          (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
          ∀ (b d : Nat),
            Int.ofNat b + Int.ofNat d ≤ k →
            let _h := k - Int.ofNat b - Int.ofNat d
            let _v_b := (F ^ b) w
            let z_d := (W * F ^ d) w
            W * F ^ d = (-E) ^ d * W ∧
              B z_d ((F ^ Int.toNat (k - Int.ofNat d)) w) =
                (-1 : Complex) ^ d * B (W w) ((F ^ Int.toNat k) w)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: SlTwoWeylRootConjugation, WeylHermitianForm, MatrixUnitProducts, FirstAxisWeylWord, WeylDifferential, MatrixTangentExponential, ComoduleOperatorExponential, ExponentialUnitCoercion, WeylOwnRootConjugation, GLRootCoordinatePoints, AdditivePointParameter, GLRootCoordinateTangent, CoordinateTangentPairing, ComodulePointMatrixCoefficient, ComoduleTangentMatrixCoefficient, ReducedCoordinatePointSeparation, AdditiveCoordinateInversion, TangentOfCoordinateInversion (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/WeylRootPowerOverlapTransfer.json), [proof](FoulkesBranching/WeylRootPowerOverlapTransfer.lean), [compilation evidence](evidence/WeylRootPowerOverlapTransfer-compile.json).

## AdmissibleBranchParameters: Converse parametrization of admissible same-tail branch pairs

Main result; compiled and axiom-checked.

### Article

All indices for $GL_m$ are zero based. Let $\gamma_0\ge\cdots\ge
\gamma_{m-1}\ge0$ be integers, $m\ge2$, and let $V=L_\gamma$ carry a
positive $U(m)$-invariant Hermitian form, with $E_{ij}^*=E_{ji}$. Put
$F=E_{10}$, $E=E_{01}$, $H=E_{00}-E_{11}$, and
\[
 W=\exp(F)\exp(-E)\exp(F).
\]
On the first two coordinates $W$ is the unitary matrix
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
For an empty product or sum below use one or zero, respectively.

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Order the coordinates as $1,2,\ldots,m-1,0$. Then $F$ becomes the
matrix unit $E_{1m}$ in one-based notation. Apply Molev's explicit
branching construction [1, Theorem 2.1, Lemma 2.6, Theorem 2.7,
Lemma 2.13]. Write $\xi_B$ for its highest vector of Levi type
$(B,c_2,\ldots,c_{m-1})$, where $\gamma_1\le B\le\gamma_0$.

Conversely, any admissible source branch
$(B,c_2,\ldots)$ and target branch $(D,c_2,\ldots)$ has
$b=B-\gamma_1$, $d=D-\gamma_1$ and
$h=p-S-b-d$. Thus $h\ge0$ is exactly the theorem's inequality.

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 4, Finish the changed-Levi statement, final paragraph; branching range p. 2 and conventions p. 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, A root-string moment proof of branching nonvanishing, p. 4, final paragraph of “Finish the changed-Levi statement,” with the interlacing range on p. 2 and the conventions on p. 1. The pinned PDF and TeX match the receipt for the reviewed article. The pinned defect ledger has no finding for this endpoint. The owner’s input.request fixes the scope to the established partial result in the actual irreducible polynomial representation, with the two Levis omitting zero-based axes 0 and 1 and the signed Weyl action. The unit-vector normalization and signed factorial pairing are part of Theorem 1’s overlap endpoint. Here m = n + 2, so the tail is empty at rank two. Branch occurrence is expressed by nonzero Levi-highest vectors with the given Levi weight. Admissibility requires the source and target weights to differ by h times the weight of F = E₁₀, with h nonnegative. Lean elaborated the type and verified the three listed TauCeti declarations and their standard Lean axioms. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=4 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem AdmissibleBranchParameters : ∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  let axis₀ : Fin (n + 2) := 0
  let axis₁ : Fin (n + 2) := 1
  let F := dE axis₁ axis₀
  let E := dE axis₀ axis₁
  let _H := dE axis₀ axis₀ - dE axis₁ axis₁
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show axis₁ ≠ axis₀ from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j))) →
  let p := γ axis₀ - γ axis₁
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S := Finset.sum Finset.univ s
  let k := p - S
  let bTail : Fin n → Int := fun j => γ axis₁ - c j + (Int.ofNat j.val + 2)
  let aTail : Fin n → Int := fun j => bTail j + s j
  0 ≤ k →
  let leviWeight : Int → Fin (n + 1) → Int := fun A => Fin.cons A c
  let omittedWeight : Int → Int := fun A => γ axis₀ - S - (A - γ axis₁)
  let sourceWeight : Int → Fin (n + 2) → Int :=
    fun B => Fin.cons (omittedWeight B) (leviWeight B)
  let targetWeight : Int → Fin (n + 2) → Int :=
    fun D => Fin.cons D (Fin.cons (omittedWeight D) c)
  let isLeviHighest : Fin (n + 2) → Int → V → Prop := fun omitted A v =>
    (∀ i : Fin (n + 1),
      dE (Fin.succAbove omitted i) (Fin.succAbove omitted i) v =
        (Int.cast (leviWeight A i) : Complex) • v) ∧
    (∀ i j : Fin (n + 1), i < j →
      dE (Fin.succAbove omitted i) (Fin.succAbove omitted j) v = 0)
  let occurs : Fin (n + 2) → Int → Prop :=
    fun omitted A => ∃ v : V, v ≠ 0 ∧ isLeviHighest omitted A v
  let rootWeight : Fin (n + 2) → Int := Fin.cons (-1) (Fin.cons 1 (fun _ : Fin n => 0))
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single axis₀ axis₀ 1 - Matrix.single axis₁ axis₁ 1 +
      Matrix.single axis₁ axis₀ 1 - Matrix.single axis₀ axis₁ 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n, 2 ≤ Int.ofNat j.val + 2 ∧ Int.ofNat j.val + 2 ≤ bTail j ∧
    aTail j = γ axis₁ - γ (Fin.succ (Fin.succ j)) + (Int.ofNat j.val + 2)) ∧
  (∀ A : Int,
    (TauCeti.Interlaces γ (leviWeight A) ↔ γ axis₁ ≤ A ∧ A ≤ γ axis₀) ∧
    (occurs axis₀ A ↔ TauCeti.Interlaces γ (leviWeight A)) ∧
    (occurs axis₁ A ↔ TauCeti.Interlaces γ (leviWeight A)) ∧
    (∀ v : V, isLeviHighest axis₀ A v → v ∈ TauCeti.weightSpace ρ (sourceWeight A)) ∧
    (∀ v : V, isLeviHighest axis₁ A v → v ∈ TauCeti.weightSpace ρ (targetWeight A))) ∧
  ∀ (B D h : Int),
    let b := B - γ axis₁
    let d := D - γ axis₁
    (occurs axis₀ B ∧ occurs axis₁ D ∧ 0 ≤ h ∧
      ∀ i : Fin (n + 2), targetWeight D i = sourceWeight B i + h * rootWeight i) ↔
    (0 ≤ b ∧ 0 ≤ d ∧ b + d ≤ k ∧ h = p - S - b - d)
```

Immediate internal dependencies: InitialLeviHighestLine.

Existing repository dependencies: none.

Immediate external dependencies: InterlacingMembership, WeylRestrictionDecomposition, WeylTorusSwap, WeylLeviRootTransport, RationalWeylModel, WeylModelRationality, HighestWeightEquivalence, WeylHighestTransvection, WeylWeightDifferential, BranchingPermutedRoots, BranchingPermutedWeight, BranchingDifferentialIrreducibility, BranchingLieHighestFromGroup, BranchingLieHighestWeightUniqueness, BranchingCentralScalarAction, BranchingBlockDiagonalTorus, BranchingFiniteRootExponential, BranchingRationalTorusWeightDecomposition, BranchingIntegralTorusCharacterInjectivity (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/AdmissibleBranchParameters.json), [proof](FoulkesBranching/AdmissibleBranchParameters.lean), [compilation evidence](evidence/AdmissibleBranchParameters-compile.json).

## RankFourUnitVectorOverlap: Full-flag regression for highest weight (8, 2, 1, 0) and tail (2, 1)

Main result; compiled and axiom-checked.

### Article

All indices for $GL_m$ are zero based. Let $\gamma_0\ge\cdots\ge
\gamma_{m-1}\ge0$ be integers, $m\ge2$, and let $V=L_\gamma$ carry a
positive $U(m)$-invariant Hermitian form, with $E_{ij}^*=E_{ji}$. Put
$F=E_{10}$, $E=E_{01}$, $H=E_{00}-E_{11}$, and
\[
 W=\exp(F)\exp(-E)\exp(F).
\]
On the first two coordinates $W$ is the unitary matrix
$\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
For an empty product or sum below use one or zero, respectively.

Choose integers $c_j$ for $2\le j\le m-1$ with
\[
 \gamma_{j-1}\ge c_j\ge\gamma_j.
\]
Define
\[
 p=\gamma_0-\gamma_1,\quad s_j=c_j-\gamma_j,\quad
 S=\sum_{j=2}^{m-1}s_j,\quad k=p-S,\quad
 b_j=\gamma_1-c_j+j,\quad a_j=b_j+s_j=\gamma_1-\gamma_j+j.
\]
Assume $k\ge0$. Each $b_j\ge j\ge2$.

Let $w$ be a unit vector of weight
\[
 (\gamma_0-S,\gamma_1,c_2,\ldots,c_{m-1})
\]
highest for the Levi on rows $1,\ldots,m-1$; branching gives a unique
such line. It has $H$-weight $k$.

In the full-flag regression $\gamma=(8,2,1,0)$ with common tail $(2,1)$,
we have $p=6$, $S=2$, $k=4$, $(b_2,b_3)=(2,4)$, and (6) gives
$\langle Ww,F^4w\rangle=90$ for unit $w$.

[Ian Xiao, A root-string moment proof of branching nonvanishing, p. 4, Scope and regression, unit-vector example using equation (6); conventions p. 1](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s A root-string moment proof of branching nonvanishing, page 4, “Scope and regression,” gives the value 90 with equation (6) and the conventions on page 1. The pinned PDF and TeX agree on the regression. The pinned defect ledger has no finding or correction for this result. The owner’s input.request specifies the actual irreducible polynomial GL module, the positive invariant Hermitian form with adjoint matrix units, the signed Weyl action on axes 0 and 1, and unit normalization within the established partial result. The fixed highest weight and tail satisfy dominance, interlacing, and k ≥ 0. The resulting Levi-highest weight is (6, 2, 2, 1). Lean elaborated the type and checked the fixed arithmetic through the shared compilation slot. https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf#page=4 https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json [Defect report](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json).

```lean
theorem RankFourUnitVectorOverlap : let γ : Fin 4 → Int := Fin.cons 8 (Fin.cons 2 (Fin.cons 1 (Fin.cons 0 Fin.elim0)))
let c : Fin 2 → Int := Fin.cons 2 (Fin.cons 1 Fin.elim0)
let index : Fin 2 → Int := fun j => Int.ofNat (Fin.val j) + 2
let p : Int := γ 0 - γ 1
let s : Fin 2 → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
let S : Int := Finset.sum Finset.univ s
let k : Int := p - S
let b : Fin 2 → Int := fun j => γ 1 - c j + index j
let a : Fin 2 → Int := fun j => b j + s j
let μ : Fin 4 → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
  (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin 4) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin 4) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin 4) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin 4 → Fin 4 → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin 4) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin 4) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin 4) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  p = 6 ∧ S = 2 ∧ k = 4 ∧ b 0 = 2 ∧ b 1 = 4 ∧
  (∀ j : Fin 2, 2 ≤ index j ∧ index j ≤ b j ∧
    a j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j) ∧
  ((gW : Matrix (Fin 4) (Fin 4) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  ∀ (w : V),
    form w w = 1 →
    w ∈ TauCeti.weightSpace ρ μ →
    (∀ i j : Fin 4, i ≠ 0 → i < j → dE i j w = 0) →
    H w = (k : Complex) • w ∧ form (W w) ((F ^ (4 : Nat)) w) = (90 : Complex)
```

Immediate internal dependencies: InitialWeylRootPowerOverlap.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RankFourUnitVectorOverlap.json), [proof](FoulkesBranching/RankFourUnitVectorOverlap.lean), [compilation evidence](evidence/RankFourUnitVectorOverlap-compile.json).

## MolevNormalizedLowererHighestness: Normalized lowering operators preserve the Levi highest condition

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let E_ab be the matrix-unit action of gl_m on a complex module. Use one-based coordinates and the upper-left gl_(m−1) Levi. Let v be a simultaneous Levi diagonal eigenvector of integral weight μ and satisfy E_ab v=0 for 1≤a<b<m. For every 1≤i<m, the explicit lowering operator z_(m,i) of (2.10) satisfies E_ab z_(m,i) v=0 for every 1≤a<b<m. In z_(m,i), each increasing chain i<i₁<⋯<i_s<m gives the ordered root product E_(i₁,i) E_(i₂,i₁) ⋯ E_(m,i_s), with E_(m,i) for the empty chain, multiplied on the right by ∏_(j in the complementary subset of {i+1,…,m−1})(h_i−h_j), where h_j=E_jj−j+1. Sum over all chains.

[A. I. Molev, Gelfand–Tsetlin bases for classical Lie algebras, pp. 10–11, equation (2.10) and the positive-root part of Lemma 2.5.](https://arxiv.org/pdf/math/0211289v2#page=13)

### Lean statement

Authored in Step 4 for use in the proof.

```lean
theorem MolevNormalizedLowererHighestness : ∀ {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (D : MolevLowererDetail.MatrixAction n V) (μ : Fin (n + 1) → Int) (v : V),
  MolevLowererDetail.LeviHighest D μ v →
  ∀ i a b : Fin (n + 1), a < b →
    MolevLowererDetail.root D a.castSucc b.castSucc (MolevLowererDetail.lowerer D i v) = 0
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiMatrixUnitLieBracket (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesBranching/MolevNormalizedLowererHighestness.lean), [compilation evidence](evidence/MolevNormalizedLowererHighestness-compile.json).

## MolevCapelliScalarAction: Ordered Capelli determinant on a cyclic highest-weight module

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let E_ab be the matrix-unit action of gl_m on a complex module generated by a highest-weight vector v_top of weight γ in the usual order. Generation means that any linear subspace containing v_top and stable under every E_ab is the whole module. For scalar u, define C_m(u) as the sum over permutations σ of sgn(σ) times the product, in increasing column order j=1,…,m, of E_(σ(j),j)+(u−j+1)δ_(σ(j),j)·1. Then C_m(u) v = (∏_(j=1)^m (u+γ_j−j+1)) v for every v and u.

[A. I. Molev, Gelfand–Tsetlin bases for classical Lie algebras, p. 16, ordered determinant (2.21), its centrality and the scalar action (2.22).](https://arxiv.org/pdf/math/0211289v2#page=18)

### Lean statement

Authored in Step 4 for use in the proof.

```lean
theorem MolevCapelliScalarAction : ∀ (m : Nat) (V : Type*) [AddCommGroup V] [Module Complex V]
    (D : Matrix (Fin m) (Fin m) Complex →ₗ⁅Complex⁆ Module.End Complex V)
    (γ : Fin m → Complex) (top : V),
  let X : Fin m → Fin m → Module.End Complex V := fun i j => D (Matrix.single i j 1)
  top ≠ 0 →
  (∀ i, X i i top = γ i • top) →
  (∀ i j, i < j → X i j top = 0) →
  (∀ W : Submodule Complex V, top ∈ W →
    (∀ i j (v : V), v ∈ W → X i j v ∈ W) → W = ⊤) →
  ∀ (u : Complex) (v : V),
    let C : Module.End Complex V := ∑ σ : Equiv.Perm (Fin m),
      (((Equiv.Perm.sign σ : ℤˣ) : Int) : Complex) •
        (List.ofFn fun j : Fin m =>
          X (σ j) j + if σ j = j then (u - (j.val : Complex)) • 1 else 0).prod
    C v = (∏ j : Fin m, (u + γ j - (j.val : Complex))) • v
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiMatrixUnitLieBracket, TauCetiCapelliCentrality, TauCetiCapelliOrderedMinor, TauCetiCapelliColumnDeterminant, TauCetiCapelliColumnAlternation, TauCetiCapelliMinorCommutator, TauCetiCapelliHighestWeightValue, TauCetiCapelliAdjacentOrderedProduct, TauCetiCapelliSignedPermutationSums, TauCetiCapelliOrderedLeibnizRule (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesBranching/MolevCapelliScalarAction.lean), [compilation evidence](evidence/MolevCapelliScalarAction-compile.json).

## MolevCapelliRaiseLowerEvaluation: Levi evaluation of Capelli at a shifted weight

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Use the column-ordered C_m(u) of (2.21) and the explicit z_(i,m), z_(m,i) of (2.9) and (2.10), with the complementary shifted diagonal factors on the right. Let v be a highest vector for the upper-left gl_(m−1) Levi, with weakly decreasing integral diagonal row μ. For each 1≤i<m put U_i=1−(μ_i−i+1). Then C_m(U_i) v = (−1)^(m−1) z_(i,m) z_(m,i) v. Substituting U_i uses the diagonal weight of v and corresponds to the coefficients-left convention of (2.25).

[A. I. Molev, Gelfand–Tsetlin bases for classical Lie algebras, pp. 15–16, equations (2.21), (2.23) and the first identity of (2.25).](https://arxiv.org/pdf/math/0211289v2#page=19)

### Lean statement

Authored in Step 4 for use in the proof.

```lean
theorem MolevCapelliRaiseLowerEvaluation : ∀ {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V],
  MolevCapelliEvaluationSupport.MolevCapelliRaiseLowerEvaluationType (n := n) (V := V)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiMatrixUnitLieBracket, CapelliBlockPermutationClassification, CapelliMinorAdjacentGenerators, CapelliRightPermDecomposeFin, CapelliListCycleNext, CapelliListCycleInteriorNext, CapelliListCycleMovedPoints (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesBranching/MolevCapelliRaiseLowerEvaluation.lean), [compilation evidence](evidence/MolevCapelliRaiseLowerEvaluation-compile.json).
