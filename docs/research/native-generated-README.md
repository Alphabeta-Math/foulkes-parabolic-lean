# Foulkes modules: parabolic prerequisites and open decomposition research

Formal verification in progress.

[Article](https://arxiv.org/pdf/2110.01055v2) · [Alphabeta Math](https://lefttosolve.com/p/arxiv-2110.01055)

## Dependency overview

16 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](proof-graph.json).

```mermaid
graph TD
  StandardSpechtPolytabloidBasis["The standard polytabloid basis of<br/>a Specht module"]
  YoungSubgroupSimpleOuterProducts["Simple modules of the product of<br/>two symmetric groups"]
  InflatedSpechtPolytabloidBasis["The basis of the inflated Specht<br/>module"]
  GeneralizedFoulkesPolytabloidModel["The induced polytabloid model and<br/>its orbit-supported basis"]
  IntersectionProfileRestrictionDecomposition["Restriction by block-intersection<br/>partition type"]
  TwoElementTransversalMatchingBasis["Matching representatives and<br/>basis for the transversal at a =<br/>2"]
  TransversalInflationInduction["Transversal inflation and<br/>induction from the two-element<br/>case"]
  TwoElementTransversalCharacter["The character of the two-element<br/>transversal"]
  TransversalRestrictionDecomposition["The generalized Foulkes<br/>transversal decomposition"]
  OrdinaryFoulkesTransversalDecomposition["The ordinary Foulkes transversal<br/>decomposition"]
  SignConstituentsSupportedOnTransversal["Sign-factor constituents are<br/>supported on the transversal"]
  RestrictedSignFactorMultiplicity["The multiplicity of a sign-factor<br/>constituent in the restriction"]
  RegularInflationInductionYoungPermutation["Induction of the inflated regular<br/>module gives a Young permutation<br/>module"]
  GeneralizedFoulkesConstituentRowBound["The generalized Foulkes embedding<br/>and constituent row bound"]
  VerticalStripInductionWithinRowBound["The vertical-strip induction<br/>constituent within the row bound"]
  FoulkesColumnExtensionMultiplicity["Multiplicity preservation under a<br/>full-column extension and top<br/>twist"]
  StandardSpechtPolytabloidBasis --> InflatedSpechtPolytabloidBasis
  InflatedSpechtPolytabloidBasis --> GeneralizedFoulkesPolytabloidModel
  GeneralizedFoulkesPolytabloidModel --> IntersectionProfileRestrictionDecomposition
  IntersectionProfileRestrictionDecomposition --> TwoElementTransversalMatchingBasis
  TwoElementTransversalMatchingBasis --> TransversalInflationInduction
  TwoElementTransversalMatchingBasis --> TwoElementTransversalCharacter
  YoungSubgroupSimpleOuterProducts --> TransversalRestrictionDecomposition
  TransversalInflationInduction --> TransversalRestrictionDecomposition
  TwoElementTransversalCharacter --> TransversalRestrictionDecomposition
  TransversalRestrictionDecomposition --> OrdinaryFoulkesTransversalDecomposition
  IntersectionProfileRestrictionDecomposition --> SignConstituentsSupportedOnTransversal
  TransversalRestrictionDecomposition --> RestrictedSignFactorMultiplicity
  SignConstituentsSupportedOnTransversal --> RestrictedSignFactorMultiplicity
  StandardSpechtPolytabloidBasis --> GeneralizedFoulkesConstituentRowBound
  RegularInflationInductionYoungPermutation --> GeneralizedFoulkesConstituentRowBound
  RestrictedSignFactorMultiplicity --> FoulkesColumnExtensionMultiplicity
  GeneralizedFoulkesConstituentRowBound --> FoulkesColumnExtensionMultiplicity
  VerticalStripInductionWithinRowBound --> FoulkesColumnExtensionMultiplicity
```

## External proofs

The proofs use [mathlib](https://github.com/leanprover-community/mathlib4); see the [full list of external proofs](EXTERNAL_PROOFS.md).

## Navigation and verification

- [PROJECT.md](PROJECT.md): statements, sources, translations and dependencies.
- [EXTERNAL_PROOFS.md](EXTERNAL_PROOFS.md): external proof ledger.
- FoulkesParabolic/: Lean declarations and proofs.
- translations/: independently reviewed types and definition values.
- evidence/: reviews, compiler diagnostics and axiom audits.

Run `lake update`, `lake exe cache get`, then `lake build`. The workflow additionally checks each declaration's axioms, permitting only propext, Classical.choice and Quot.sound.
