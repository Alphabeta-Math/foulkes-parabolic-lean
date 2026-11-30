# Root-string moments and all-rank branching nonvanishing

All listed results compiled and passed the axiom audit.

[Article](https://raw.githubusercontent.com/Alphabeta-Math/foulkes-parabolic-lean/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.pdf) · [Alphabeta Math](https://github.com/Alphabeta-Math/foulkes-parabolic-lean/blob/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.tex)

## Dependency overview

20 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](proof-graph.json).

```mermaid
graph TD
  RisingFactorial["Rising factorial"]
  InitialLeviHighestLine["Existence and uniqueness of the<br/>starting Levi-highest line"]
  RootPowerBranchingNonvanishing["Theorem 1. Root-power overlap for<br/>the two omitted-axis Levis"]
  BranchingRaisingCoefficient["Exact branching raising<br/>coefficient"]
  BranchingSquaredNorm["Exact branching squared norm"]
  BranchingStepNormRatio["Adjacent branching norm ratios<br/>and the norm of one root step"]
  RootStringNormMoments["Root-string squared norms and<br/>terminal vanishing"]
  SuTwoMomentIdentity["Lemma 2. An SU(2) moment identity"]
  IrreducibleSuTwoMomentsAndOverlap["Squared norms and Weyl overlap in<br/>a symmetric-power component"]
  IrreducibleSuTwoMomentPolynomial["Binomial expansion of the<br/>irreducible moment polynomial"]
  BranchingMomentDerivative["Derivative of the branching<br/>moment polynomial at minus one"]
  RisingFactorialRatioPolynomial["Shifted rising-factorial ratio<br/>and its product's leading<br/>coefficient"]
  PolynomialFiniteDifferenceIdentity["Alternating finite difference of<br/>a polynomial of degree at most S"]
  InitialWeylRootPowerOverlap["Signed nonzero factorial overlap<br/>for the starting highest vector"]
  RootPowerLeviHighestVectors["Highest vectors and weights for<br/>the two Levis"]
  WeylRootPowerOverlapTransfer["Weyl conjugation and signed<br/>adjoint transfer of root powers"]
  AdmissibleBranchParameters["Converse parametrization of<br/>admissible same-tail branch pairs"]
  MolevNormalizedLowererHighestness["Normalized lowering operators<br/>preserve the Levi highest<br/>condition"]
  MolevCapelliScalarAction["Ordered Capelli determinant on a<br/>cyclic highest-weight module"]
  MolevCapelliRaiseLowerEvaluation["Levi evaluation of Capelli at a<br/>shifted weight"]
  InitialWeylRootPowerOverlap --> RootPowerBranchingNonvanishing
  RootPowerLeviHighestVectors --> RootPowerBranchingNonvanishing
  WeylRootPowerOverlapTransfer --> RootPowerBranchingNonvanishing
  AdmissibleBranchParameters --> RootPowerBranchingNonvanishing
  MolevNormalizedLowererHighestness --> BranchingRaisingCoefficient
  MolevCapelliScalarAction --> BranchingRaisingCoefficient
  MolevCapelliRaiseLowerEvaluation --> BranchingRaisingCoefficient
  BranchingRaisingCoefficient --> BranchingSquaredNorm
  BranchingSquaredNorm --> BranchingStepNormRatio
  RisingFactorial --> RootStringNormMoments
  InitialLeviHighestLine --> RootStringNormMoments
  BranchingStepNormRatio --> RootStringNormMoments
  IrreducibleSuTwoMomentsAndOverlap --> SuTwoMomentIdentity
  IrreducibleSuTwoMomentPolynomial --> SuTwoMomentIdentity
  RisingFactorial --> IrreducibleSuTwoMomentsAndOverlap
  RootStringNormMoments --> BranchingMomentDerivative
  RisingFactorial --> RisingFactorialRatioPolynomial
  SuTwoMomentIdentity --> InitialWeylRootPowerOverlap
  BranchingMomentDerivative --> InitialWeylRootPowerOverlap
  RisingFactorialRatioPolynomial --> InitialWeylRootPowerOverlap
  PolynomialFiniteDifferenceIdentity --> InitialWeylRootPowerOverlap
  RootStringNormMoments --> RootPowerLeviHighestVectors
  InitialLeviHighestLine --> AdmissibleBranchParameters
```

[Proof dependency graph](proof-graph.json) includes exact Lean suppliers and coverage.

## External proofs

The proofs use [mathlib](https://github.com/leanprover-community/mathlib4); see the [full list of external proofs](EXTERNAL_PROOFS.md).

## Navigation and verification

- [PROJECT.md](PROJECT.md): statements, sources, translations and dependencies.
- [EXTERNAL_PROOFS.md](EXTERNAL_PROOFS.md): external proof ledger.
- FoulkesBranching/: Lean declarations and proofs.
- translations/: independently reviewed types and definition values.
- evidence/: reviews, compiler diagnostics and axiom audits.

Run `lake update`, `lake exe cache get`, then `lake build`. The workflow additionally checks each declaration's axioms, permitting only propext, Classical.choice and Quot.sound.
