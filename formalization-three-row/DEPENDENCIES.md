# Full dependency graph

Every active planned endpoint and its immediate dependencies. [Exact proof suppliers and verification](proof-graph.json).

```mermaid
graph TD
  FoulkesPermutationModule["FoulkesPermutationModule"]
  TrivialInductionCosetPermutation --> FoulkesPermutationModule
  GaussianRectangleEnumeration["GaussianRectangleEnumeration"]
  GaussianProductMultiplicity["GaussianProductMultiplicity"]
  WeylAlternation --> GaussianProductMultiplicity
  GaussianSimplification --> GaussianProductMultiplicity
  FoulkesFrobeniusCharacteristic["FoulkesFrobeniusCharacteristic"]
  ThirdWeightPolynomials["ThirdWeightPolynomials"]
  FoulkesFrobeniusCharacteristic --> ThirdWeightPolynomials
  MackeyDoubleCosetMultiplicity["MackeyDoubleCosetMultiplicity"]
  TrivialInductionCosetPermutation --> MackeyDoubleCosetMultiplicity
  ParabolicIntersectionMatrices["ParabolicIntersectionMatrices"]
  UnorderedIntersectionTripleWeights["UnorderedIntersectionTripleWeights"]
  MackeyDoubleCosetMultiplicity --> UnorderedIntersectionTripleWeights
  ParabolicIntersectionMatrices --> UnorderedIntersectionTripleWeights
  LowThirdWeightFormulas["LowThirdWeightFormulas"]
  UnorderedIntersectionTripleWeights --> LowThirdWeightFormulas
  UnorderedCoordinatePairGeneratingFunction --> LowThirdWeightFormulas
  UnorderedCoordinatePairGeneratingFunction["UnorderedCoordinatePairGeneratingFunction"]
  GaussianRectangleEnumeration --> UnorderedCoordinatePairGeneratingFunction
  WeylAlternation["WeylAlternation"]
  SixTermWeylExpansion --> WeylAlternation
  ThirdWeightPolynomials --> WeylAlternation
  SixTermWeylExpansion["SixTermWeylExpansion"]
  ThreeVariableSchurSpecialization["ThreeVariableSchurSpecialization"]
  GaussianSimplification["GaussianSimplification"]
  GaussianRationalIdentities --> GaussianSimplification
  LowThirdWeightFormulas --> GaussianSimplification
  GaussianRationalIdentities["GaussianRationalIdentities"]
  GaussianRectangleEnumeration --> GaussianRationalIdentities
  KohTreeType["KohTreeType"]
  KohTreeExpansion["KohTreeExpansion"]
  KohTreeType --> KohTreeExpansion
  MarkedKohTreePairs["MarkedKohTreePairs"]
  KohTreeExpansion --> MarkedKohTreePairs
  PositiveCountingRule["PositiveCountingRule"]
  GaussianProductMultiplicity --> PositiveCountingRule
  KohTreeExpansion --> PositiveCountingRule
  MarkedKohTreePairs --> PositiveCountingRule
  QIntegerProductMarkingIdentity --> PositiveCountingRule
  QIntegerProductMarkingIdentity["QIntegerProductMarkingIdentity"]
  MarkedKohTreePairs --> QIntegerProductMarkingIdentity
  QIntegerProductDecomposition --> QIntegerProductMarkingIdentity
  KohTreeExpansion --> QIntegerProductMarkingIdentity
  BlockSizeFourPairCount["BlockSizeFourPairCount"]
  GaussianProductMultiplicity --> BlockSizeFourPairCount
  TwoRowRectangleChainDecomposition --> BlockSizeFourPairCount
  QIntegerProductDecomposition --> BlockSizeFourPairCount
  GaussianRectangleEnumeration --> BlockSizeFourPairCount
  TwoRowRectangleChainDecomposition["TwoRowRectangleChainDecomposition"]
  GaussianRectangleEnumeration --> TwoRowRectangleChainDecomposition
  QIntegerProductDecomposition["QIntegerProductDecomposition"]
  RepeatedThirdWeightCorrection["RepeatedThirdWeightCorrection"]
  UnorderedCoordinatePairGeneratingFunction --> RepeatedThirdWeightCorrection
  LowThirdWeightFormulas --> RepeatedThirdWeightCorrection
  WeylAlternation --> RepeatedThirdWeightCorrection
  RepeatedWeightCounterexample["RepeatedWeightCounterexample"]
  LowThirdWeightFormulas --> RepeatedWeightCounterexample
  SixTermWeylExpansion --> RepeatedWeightCounterexample
  UnorderedIntersectionTripleWeights --> RepeatedWeightCounterexample
  SwapDifferenceCancellation["SwapDifferenceCancellation"]
  RepeatedThirdWeightCorrection --> SwapDifferenceCancellation
  GaussianRectangleEnumeration --> SwapDifferenceCancellation
  ComplexSpechtModule["ComplexSpechtModule"]
  TrivialInductionCosetPermutation["TrivialInductionCosetPermutation"]
  ComplexCharacterFrobeniusReciprocity["ComplexCharacterFrobeniusReciprocity"]
```
