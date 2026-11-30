# Three-row Foulkes constituents: faithful formalization of an intermediate family

All listed results compiled and passed the axiom audit.

[Article](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf) · [Alphabeta Math](https://github.com/Alphabeta-Math/foulkes-parabolic-lean/blob/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.tex)

## Dependency overview

20 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](proof-graph.json).

```mermaid
graph TD
  GaussianRectangleEnumeration["Gaussian polynomial and rectangle<br/>enumeration"]
  GaussianProductMultiplicity["Gaussian-product coefficient<br/>formula"]
  FoulkesFrobeniusCharacteristic["Frobenius characteristic of the<br/>Foulkes module"]
  ThirdWeightPolynomials["Monomial coefficients and<br/>third-weight generating<br/>polynomials"]
  MackeyDoubleCosetMultiplicity["Permutation character<br/>multiplicity as a double-coset<br/>count"]
  ParabolicIntersectionMatrices["Intersection matrices and<br/>forgetting column order"]
  UnorderedIntersectionTripleWeights["Multiset description of the<br/>monomial coefficients"]
  LowThirdWeightFormulas["The first three third-weight<br/>polynomials"]
  UnorderedCoordinatePairGeneratingFunction["Sum generating function of<br/>unordered second-coordinate pairs"]
  WeylAlternation["Weyl alternation"]
  SixTermWeylExpansion["Six-term Weyl weight expansion"]
  GaussianSimplification["Gaussian simplification"]
  GaussianRationalIdentities["Rational identities in the<br/>Gaussian simplification"]
  KohTreeType["KOH-tree labels and child<br/>parameters"]
  KohTreeExpansion["KOH-tree expansion with finite<br/>sums and integral nonnegative<br/>shifts"]
  MarkedKohTreePairs["Definition of the marked KOH-tree<br/>pairs"]
  QIntegerProductDecomposition["Product of two q-integers"]
  RepeatedThirdWeightCorrection["Correction for a repeated<br/>third-weight-one monomial"]
  ComplexSpechtModule["Complex polytabloid Specht module"]
  TrivialInductionCosetPermutation["Induction of the trivial module<br/>on left cosets"]
  WeylAlternation --> GaussianProductMultiplicity
  GaussianSimplification --> GaussianProductMultiplicity
  FoulkesFrobeniusCharacteristic --> ThirdWeightPolynomials
  TrivialInductionCosetPermutation --> MackeyDoubleCosetMultiplicity
  MackeyDoubleCosetMultiplicity --> UnorderedIntersectionTripleWeights
  ParabolicIntersectionMatrices --> UnorderedIntersectionTripleWeights
  UnorderedIntersectionTripleWeights --> LowThirdWeightFormulas
  UnorderedCoordinatePairGeneratingFunction --> LowThirdWeightFormulas
  GaussianRectangleEnumeration --> UnorderedCoordinatePairGeneratingFunction
  ThirdWeightPolynomials --> WeylAlternation
  SixTermWeylExpansion --> WeylAlternation
  LowThirdWeightFormulas --> GaussianSimplification
  GaussianRationalIdentities --> GaussianSimplification
  GaussianRectangleEnumeration --> GaussianRationalIdentities
  KohTreeType --> KohTreeExpansion
  KohTreeExpansion --> MarkedKohTreePairs
  LowThirdWeightFormulas --> RepeatedThirdWeightCorrection
  WeylAlternation --> RepeatedThirdWeightCorrection
```

[Proof dependency graph](proof-graph.json) includes exact Lean suppliers and coverage.

## External proofs

The proofs use [mathlib](https://github.com/leanprover-community/mathlib4); see the [full list of external proofs](EXTERNAL_PROOFS.md).

## Navigation and verification

- [PROJECT.md](PROJECT.md): statements, sources, translations and dependencies.
- [EXTERNAL_PROOFS.md](EXTERNAL_PROOFS.md): external proof ledger.
- FoulkesThreeRow/: Lean declarations and proofs.
- translations/: independently reviewed types and definition values.
- evidence/: reviews, compiler diagnostics and axiom audits.

Run `lake update`, `lake exe cache get`, then `lake build`. The workflow additionally checks each declaration's axioms, permitting only propext, Classical.choice and Quot.sound.
