# Full dependency graph

Every active planned endpoint and its immediate dependencies. [Exact proof suppliers and verification](proof-graph.json).

```mermaid
graph TD
  FoulkesPermutationModule["FoulkesPermutationModule"]
  ComplexSpechtModule --> FoulkesPermutationModule
  TrivialInductionCosetPermutation --> FoulkesPermutationModule
  GaussianRectangleEnumeration["GaussianRectangleEnumeration"]
  GaussianProductMultiplicity["GaussianProductMultiplicity"]
  WeylAlternation --> GaussianProductMultiplicity
  GaussianSimplification --> GaussianProductMultiplicity
  FoulkesFrobeniusCharacteristic["FoulkesFrobeniusCharacteristic"]
  FoulkesPermutationModule --> FoulkesFrobeniusCharacteristic
  FrobeniusCharacteristicMap --> FoulkesFrobeniusCharacteristic
  CompleteHomogeneousPowerSumExpansion --> FoulkesFrobeniusCharacteristic
  ThirdWeightPolynomials["ThirdWeightPolynomials"]
  FoulkesFrobeniusCharacteristic --> ThirdWeightPolynomials
  FrobeniusCharacteristicMap --> ThirdWeightPolynomials
  MackeyDoubleCosetMultiplicity["MackeyDoubleCosetMultiplicity"]
  FoulkesPermutationModule --> MackeyDoubleCosetMultiplicity
  ComplexCharacterFrobeniusReciprocity --> MackeyDoubleCosetMultiplicity
  MackeyRestrictionFormula --> MackeyDoubleCosetMultiplicity
  ParabolicIntersectionMatrices["ParabolicIntersectionMatrices"]
  FoulkesPermutationModule --> ParabolicIntersectionMatrices
  UnorderedIntersectionTripleWeights["UnorderedIntersectionTripleWeights"]
  ThirdWeightPolynomials --> UnorderedIntersectionTripleWeights
  MackeyDoubleCosetMultiplicity --> UnorderedIntersectionTripleWeights
  ParabolicIntersectionMatrices --> UnorderedIntersectionTripleWeights
  LowThirdWeightFormulas["LowThirdWeightFormulas"]
  ThirdWeightPolynomials --> LowThirdWeightFormulas
  UnorderedIntersectionTripleWeights --> LowThirdWeightFormulas
  GaussianRectangleEnumeration --> LowThirdWeightFormulas
  UnorderedCoordinatePairGeneratingFunction --> LowThirdWeightFormulas
  UnorderedCoordinatePairGeneratingFunction["UnorderedCoordinatePairGeneratingFunction"]
  GaussianRectangleEnumeration --> UnorderedCoordinatePairGeneratingFunction
  UnorderedIntersectionTripleWeights --> UnorderedCoordinatePairGeneratingFunction
  WeylAlternation["WeylAlternation"]
  SixTermWeylExpansion --> WeylAlternation
  SixTermWeylExpansion["SixTermWeylExpansion"]
  FoulkesPermutationModule --> SixTermWeylExpansion
  ThirdWeightPolynomials --> SixTermWeylExpansion
  ThreeVariableSchurSpecialization --> SixTermWeylExpansion
  ThreeVariableSchurSpecialization["ThreeVariableSchurSpecialization"]
  StableSchurBialternant --> ThreeVariableSchurSpecialization
  GaussianSimplification["GaussianSimplification"]
  GaussianRationalIdentities --> GaussianSimplification
  LowThirdWeightFormulas --> GaussianSimplification
  GaussianRationalIdentities["GaussianRationalIdentities"]
  LowThirdWeightFormulas --> GaussianRationalIdentities
  GaussianRectangleEnumeration --> GaussianRationalIdentities
  KohTreeType["KohTreeType"]
  KohTreeExpansion["KohTreeExpansion"]
  KohTreeType --> KohTreeExpansion
  GaussianRectangleEnumeration --> KohTreeExpansion
  MarkedKohTreePairs["MarkedKohTreePairs"]
  KohTreeType --> MarkedKohTreePairs
  KohTreeExpansion --> MarkedKohTreePairs
  PositiveCountingRule["PositiveCountingRule"]
  GaussianProductMultiplicity --> PositiveCountingRule
  KohTreeExpansion --> PositiveCountingRule
  MarkedKohTreePairs --> PositiveCountingRule
  QIntegerProductMarkingIdentity --> PositiveCountingRule
  QIntegerProductMarkingIdentity["QIntegerProductMarkingIdentity"]
  MarkedKohTreePairs --> QIntegerProductMarkingIdentity
  QIntegerProductDecomposition --> QIntegerProductMarkingIdentity
  BlockSizeFourPairCount["BlockSizeFourPairCount"]
  GaussianProductMultiplicity --> BlockSizeFourPairCount
  TwoRowRectangleChainDecomposition --> BlockSizeFourPairCount
  QIntegerProductDecomposition --> BlockSizeFourPairCount
  TwoRowRectangleChainDecomposition["TwoRowRectangleChainDecomposition"]
  GaussianRectangleEnumeration --> TwoRowRectangleChainDecomposition
  QIntegerProductDecomposition["QIntegerProductDecomposition"]
  GaussianRectangleEnumeration --> QIntegerProductDecomposition
  RepeatedThirdWeightCorrection["RepeatedThirdWeightCorrection"]
  UnorderedCoordinatePairGeneratingFunction --> RepeatedThirdWeightCorrection
  LowThirdWeightFormulas --> RepeatedThirdWeightCorrection
  SixTermWeylExpansion --> RepeatedThirdWeightCorrection
  RepeatedWeightCounterexample["RepeatedWeightCounterexample"]
  RepeatedThirdWeightCorrection --> RepeatedWeightCounterexample
  LowThirdWeightFormulas --> RepeatedWeightCounterexample
  SixTermWeylExpansion --> RepeatedWeightCounterexample
  SwapDifferenceCancellation["SwapDifferenceCancellation"]
  RepeatedThirdWeightCorrection --> SwapDifferenceCancellation
  GaussianRectangleEnumeration --> SwapDifferenceCancellation
  SixTermWeylExpansion --> SwapDifferenceCancellation
  ComplexSpechtModule["ComplexSpechtModule"]
  TrivialInductionCosetPermutation["TrivialInductionCosetPermutation"]
  FrobeniusCharacteristicMap["FrobeniusCharacteristicMap"]
  CompleteHomogeneousPowerSumExpansion["CompleteHomogeneousPowerSumExpansion"]
  ComplexCharacterFrobeniusReciprocity["ComplexCharacterFrobeniusReciprocity"]
  MackeyRestrictionFormula["MackeyRestrictionFormula"]
  StableSchurBialternant["StableSchurBialternant"]
```
