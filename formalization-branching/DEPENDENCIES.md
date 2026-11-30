# Full dependency graph

Every active planned endpoint and its immediate dependencies. [Exact proof suppliers and verification](proof-graph.json).

```mermaid
graph TD
  RisingFactorial["RisingFactorial"]
  VandermondeIdentity["VandermondeIdentity"]
  FiniteDimensionalSlTwoRepresentations["FiniteDimensionalSlTwoRepresentations"]
  InitialLeviHighestLine["InitialLeviHighestLine"]
  RootPowerBranchingNonvanishing["RootPowerBranchingNonvanishing"]
  InitialWeylRootPowerOverlap --> RootPowerBranchingNonvanishing
  RootPowerLeviHighestVectors --> RootPowerBranchingNonvanishing
  WeylRootPowerOverlapTransfer --> RootPowerBranchingNonvanishing
  AdmissibleBranchParameters --> RootPowerBranchingNonvanishing
  InitialLeviHighestLine --> RootPowerBranchingNonvanishing
  AdmissibleBranchingOverlapNonvanishing["AdmissibleBranchingOverlapNonvanishing"]
  RootPowerBranchingNonvanishing --> AdmissibleBranchingOverlapNonvanishing
  AdmissibleBranchParameters --> AdmissibleBranchingOverlapNonvanishing
  BranchingRaisingCoefficient["BranchingRaisingCoefficient"]
  MolevNormalizedLowererHighestness --> BranchingRaisingCoefficient
  MolevCapelliScalarAction --> BranchingRaisingCoefficient
  MolevCapelliRaiseLowerEvaluation --> BranchingRaisingCoefficient
  BranchingSquaredNorm["BranchingSquaredNorm"]
  BranchingRaisingCoefficient --> BranchingSquaredNorm
  BranchingStepNormRatio["BranchingStepNormRatio"]
  BranchingRaisingCoefficient --> BranchingStepNormRatio
  BranchingSquaredNorm --> BranchingStepNormRatio
  RootStringNormMoments["RootStringNormMoments"]
  InitialLeviHighestLine --> RootStringNormMoments
  BranchingRaisingCoefficient --> RootStringNormMoments
  BranchingStepNormRatio --> RootStringNormMoments
  RisingFactorial --> RootStringNormMoments
  SuTwoMomentIdentity["SuTwoMomentIdentity"]
  FiniteDimensionalSlTwoRepresentations --> SuTwoMomentIdentity
  IrreducibleSuTwoMomentsAndOverlap --> SuTwoMomentIdentity
  IrreducibleSuTwoMomentPolynomial --> SuTwoMomentIdentity
  IrreducibleSuTwoMomentsAndOverlap["IrreducibleSuTwoMomentsAndOverlap"]
  FiniteDimensionalSlTwoRepresentations --> IrreducibleSuTwoMomentsAndOverlap
  RisingFactorial --> IrreducibleSuTwoMomentsAndOverlap
  IrreducibleSuTwoMomentPolynomial["IrreducibleSuTwoMomentPolynomial"]
  VandermondeIdentity --> IrreducibleSuTwoMomentPolynomial
  BranchingMomentDerivative["BranchingMomentDerivative"]
  RootStringNormMoments --> BranchingMomentDerivative
  RisingFactorialRatioPolynomial["RisingFactorialRatioPolynomial"]
  RisingFactorial --> RisingFactorialRatioPolynomial
  PolynomialFiniteDifferenceIdentity["PolynomialFiniteDifferenceIdentity"]
  InitialWeylRootPowerOverlap["InitialWeylRootPowerOverlap"]
  SuTwoMomentIdentity --> InitialWeylRootPowerOverlap
  BranchingMomentDerivative --> InitialWeylRootPowerOverlap
  RisingFactorialRatioPolynomial --> InitialWeylRootPowerOverlap
  PolynomialFiniteDifferenceIdentity --> InitialWeylRootPowerOverlap
  RootStringNormMoments --> InitialWeylRootPowerOverlap
  RootPowerLeviHighestVectors["RootPowerLeviHighestVectors"]
  InitialLeviHighestLine --> RootPowerLeviHighestVectors
  RootStringNormMoments --> RootPowerLeviHighestVectors
  WeylRootPowerOverlapTransfer["WeylRootPowerOverlapTransfer"]
  AdmissibleBranchParameters["AdmissibleBranchParameters"]
  InitialLeviHighestLine --> AdmissibleBranchParameters
  RankFourUnitVectorOverlap["RankFourUnitVectorOverlap"]
  InitialWeylRootPowerOverlap --> RankFourUnitVectorOverlap
  MolevNormalizedLowererHighestness["MolevNormalizedLowererHighestness"]
  MolevCapelliScalarAction["MolevCapelliScalarAction"]
  MolevCapelliRaiseLowerEvaluation["MolevCapelliRaiseLowerEvaluation"]
```
