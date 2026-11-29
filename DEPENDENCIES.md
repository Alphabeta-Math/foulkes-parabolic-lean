# Full dependency graph

Every active planned endpoint and its immediate dependencies. [Exact proof suppliers and verification](proof-graph.json).

```mermaid
graph TD
  StandardSpechtPolytabloidBasis["StandardSpechtPolytabloidBasis"]
  YoungSubgroupSimpleOuterProducts["YoungSubgroupSimpleOuterProducts"]
  InflatedSpechtPolytabloidBasis["InflatedSpechtPolytabloidBasis"]
  StandardSpechtPolytabloidBasis --> InflatedSpechtPolytabloidBasis
  GeneralizedFoulkesPolytabloidModel["GeneralizedFoulkesPolytabloidModel"]
  InflatedSpechtPolytabloidBasis --> GeneralizedFoulkesPolytabloidModel
  IntersectionProfileRestrictionDecomposition["IntersectionProfileRestrictionDecomposition"]
  GeneralizedFoulkesPolytabloidModel --> IntersectionProfileRestrictionDecomposition
  TwoElementTransversalMatchingBasis["TwoElementTransversalMatchingBasis"]
  IntersectionProfileRestrictionDecomposition --> TwoElementTransversalMatchingBasis
  TransversalInflationInduction["TransversalInflationInduction"]
  GeneralizedFoulkesPolytabloidModel --> TransversalInflationInduction
  IntersectionProfileRestrictionDecomposition --> TransversalInflationInduction
  TwoElementTransversalMatchingBasis --> TransversalInflationInduction
  TwoElementTransversalCharacter["TwoElementTransversalCharacter"]
  TwoElementTransversalMatchingBasis --> TwoElementTransversalCharacter
  GeneralizedFoulkesPolytabloidModel --> TwoElementTransversalCharacter
  TransversalRestrictionDecomposition["TransversalRestrictionDecomposition"]
  YoungSubgroupSimpleOuterProducts --> TransversalRestrictionDecomposition
  TransversalInflationInduction --> TransversalRestrictionDecomposition
  TwoElementTransversalCharacter --> TransversalRestrictionDecomposition
  OrdinaryFoulkesTransversalDecomposition["OrdinaryFoulkesTransversalDecomposition"]
  TransversalRestrictionDecomposition --> OrdinaryFoulkesTransversalDecomposition
  SignConstituentsSupportedOnTransversal["SignConstituentsSupportedOnTransversal"]
  GeneralizedFoulkesPolytabloidModel --> SignConstituentsSupportedOnTransversal
  IntersectionProfileRestrictionDecomposition --> SignConstituentsSupportedOnTransversal
  RestrictedSignFactorMultiplicity["RestrictedSignFactorMultiplicity"]
  SignConstituentsSupportedOnTransversal --> RestrictedSignFactorMultiplicity
  TransversalRestrictionDecomposition --> RestrictedSignFactorMultiplicity
  RegularInflationInductionYoungPermutation["RegularInflationInductionYoungPermutation"]
  GeneralizedFoulkesConstituentRowBound["GeneralizedFoulkesConstituentRowBound"]
  RegularInflationInductionYoungPermutation --> GeneralizedFoulkesConstituentRowBound
  StandardSpechtPolytabloidBasis --> GeneralizedFoulkesConstituentRowBound
  VerticalStripInductionWithinRowBound["VerticalStripInductionWithinRowBound"]
  FoulkesColumnExtensionMultiplicity["FoulkesColumnExtensionMultiplicity"]
  RestrictedSignFactorMultiplicity --> FoulkesColumnExtensionMultiplicity
  GeneralizedFoulkesConstituentRowBound --> FoulkesColumnExtensionMultiplicity
  VerticalStripInductionWithinRowBound --> FoulkesColumnExtensionMultiplicity
```
