# Final English–Lean endpoint coverage

The review policy is two independent GPT-6.1 Sol/high endpoint reviewers. Reviews check definitions, assumptions and conclusions against the supplied English; Lean compilation and axiom checks establish the formal proofs separately. No reviewer vote substitutes for proof evidence.

## Original planned endpoints

The [exact-type native review index](native-endpoint-coverage.json) binds both accepted native review records to each current translation: all 29 third-row endpoints and all 21 original branching endpoints. The source English articles also have separate two-review English proof records in [three-row](english-three-row-20261130) and [branching](general-overlap-english).

The three branching items added during proof authoring have supplemental two-review coverage and compiled exact-type connections to their registered modules:

- `MolevNormalizedLowererHighestness`: [original supplemental decisions](supplemental-endpoints).
- `MolevCapelliRaiseLowerEvaluation`: [original supplemental decisions](supplemental-endpoints).
- `MolevCapelliScalarAction`: [final arbitrary-rank, complex-weight, nonzero-top decisions](capelli-scalar-nonzero). Earlier narrower/rejected candidates are retained as history and do not count as acceptance.

The [compiled connection index](supplemental-endpoints/connections/coverage.json) binds those reviewed endpoints to actual registered source hashes. Together these cover the 53 registered planned items. The [final closed-import checks](final-reviewed-endpoints) independently connect every registered declaration to its exact saved reviewed theorem type or definition value, with source/artifact and axiom bindings.

## Substantial support declarations

These important support results have English statements/proofs in Chapter 3 of the [combined article](../../english/foulkes-partial-results.pdf), with [self-contained LaTeX](../../english/foulkes-partial-results.tex) and [preserved source notes](../../english/source-notes). Exact review inputs and accepted decisions are retained:

| Support | Final coverage |
| --- | --- |
| Root subgroup polynomial, actual differential coefficient, finite exponential, interlacing highest line, irreducible SL2 decomposition/moments, Lie-form moment identity | [Six Lie support endpoints](lie-support-endpoints) |
| Column/row minor equality, column move, weight cut, right normalization | [First four Capelli support endpoints](capelli-support-endpoints); the unchanged prefix and later English clarification are explicitly bound |
| Left normalization with the uniform conversion premise for every D,i,u | [Fresh final left-normalization reviews](capelli-left-final) |
| One-step unconditional KOH expansion | [KOH support endpoint](koh-support-endpoints) |
| Both generic commutative-ring finite-difference identities | [Supplemental decisions and compiled connections](supplemental-endpoints/connections/coverage.json) |

The main KOH tree endpoint additionally has a [compiled exact reviewed connection](english-three-row-20261130/connections). Ordinary internal calculations and private lemmas remain proof decomposition; they are not additional independent endpoint-review assignments.

## Repairs and provenance

The scalar translation was generalized from integral weights/rank at least two to complex weights/arbitrary rank, and its highest vector was made explicitly nonzero. The left-normalization English was clarified to match its uniform Lean premise. Both final endpoints received two fresh acceptances. These are generated-translation repairs, not errors attributed to Molev.

A final dependency audit found an undeclared direct use of a coset-permutation supplier. The author repaired the Frobenius-characteristic bridge using exact induction isomorphisms; its English and Lean endpoint were unchanged. The native driver recompiled the affected consumers and the coordinator accepted the final graph. The [consumer replay record](../../workflow/audit-consumer-replay.json) preserves the byte-identical already-authored consumer proposals.

Quantum-minor formula locators were corrected to Molev (2.35), (2.36) and Proposition 2.19/(2.38), with the [source-bound locator record](../research/branching-support/citation-locator-repair.json). Proof adaptations preserve actual TauCeti revision/license provenance; none are represented as a theorem supplied by Ian Xiao's string-diagram paper.

## Consolidated presentation

The owner subsequently requested one article containing all five former English PDFs. [The consolidation receipt](../../english/consolidation-receipt.json) verifies reversible preservation of their mathematical bodies; only document structure, shared metadata, reference identifiers and bibliography placement changed. Native Lean sources, translations and review decisions are unchanged. Historical standalone-document receipts and their exact versions are preserved in [source notes](../../english/source-notes/README.md) and at revision 8c2506a.
