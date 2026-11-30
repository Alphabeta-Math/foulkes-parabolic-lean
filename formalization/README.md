# Three-row Foulkes constituents: faithful formalization of an intermediate family

Formal verification in progress.

[Article](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.pdf) · [Alphabeta Math](https://github.com/Alphabeta-Math/foulkes-parabolic-lean/blob/a8819d7d484444e4914a0736dc3ba8b952523fb8/english/three-row-two.tex)

## Dependency overview

20 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](proof-graph.json).

```mermaid
graph TD
  FoulkesPermutationModule["Foulkes permutation module and<br/>Specht multiplicity"]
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
  ThreeVariableSchurSpecialization["Preservation of Schur<br/>coefficients in three variables"]
  GaussianSimplification["Gaussian simplification"]
  GaussianRationalIdentities["Rational identities in the<br/>Gaussian simplification"]
  ComplexSpechtModule["Complex polytabloid Specht module"]
  TrivialInductionCosetPermutation["Induction of the trivial module<br/>on left cosets"]
  FrobeniusCharacteristicMap["Frobenius characteristic of a<br/>complex class function"]
  CompleteHomogeneousPowerSumExpansion["Power-sum expansion of complete<br/>homogeneous functions"]
  StableSchurBialternant["Stable Schur function by<br/>bialternants"]
  ComplexSpechtModule --> FoulkesPermutationModule
  TrivialInductionCosetPermutation --> FoulkesPermutationModule
  WeylAlternation --> GaussianProductMultiplicity
  GaussianSimplification --> GaussianProductMultiplicity
  FoulkesPermutationModule --> FoulkesFrobeniusCharacteristic
  FrobeniusCharacteristicMap --> FoulkesFrobeniusCharacteristic
  CompleteHomogeneousPowerSumExpansion --> FoulkesFrobeniusCharacteristic
  FoulkesFrobeniusCharacteristic --> ThirdWeightPolynomials
  FoulkesPermutationModule --> MackeyDoubleCosetMultiplicity
  FoulkesPermutationModule --> ParabolicIntersectionMatrices
  ThirdWeightPolynomials --> UnorderedIntersectionTripleWeights
  MackeyDoubleCosetMultiplicity --> UnorderedIntersectionTripleWeights
  ParabolicIntersectionMatrices --> UnorderedIntersectionTripleWeights
  UnorderedCoordinatePairGeneratingFunction --> LowThirdWeightFormulas
  GaussianRectangleEnumeration --> UnorderedCoordinatePairGeneratingFunction
  UnorderedIntersectionTripleWeights --> UnorderedCoordinatePairGeneratingFunction
  SixTermWeylExpansion --> WeylAlternation
  ThirdWeightPolynomials --> SixTermWeylExpansion
  ThreeVariableSchurSpecialization --> SixTermWeylExpansion
  StableSchurBialternant --> ThreeVariableSchurSpecialization
  GaussianRationalIdentities --> GaussianSimplification
  LowThirdWeightFormulas --> GaussianRationalIdentities
```

## External proofs

The proofs use [mathlib](https://github.com/leanprover-community/mathlib4); see the [full list of external proofs](EXTERNAL_PROOFS.md).

## Navigation and verification

- [PROJECT.md](PROJECT.md): statements, sources, translations and dependencies.
- [EXTERNAL_PROOFS.md](EXTERNAL_PROOFS.md): external proof ledger.
- FoulkesThreeRow/: Lean declarations and proofs.
- translations/: independently reviewed types and definition values.
- evidence/: reviews, compiler diagnostics and axiom audits.

Run `lake update`, `lake exe cache get`, then `lake build`. The workflow additionally checks each declaration's axioms, permitting only propext, Classical.choice and Quot.sound.
