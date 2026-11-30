# Foulkes partial-result closeout

The owner-authorized fallback is complete: two proved partial results have English, LaTeX, PDF and Lean versions in the public `Alphabeta-Math/foulkes-parabolic-lean` repository. The original uniform positive Specht-decomposition problem for arbitrary Foulkes modules remains unresolved.

## Exact mathematical scope

1. **Third-row-two constituents.** For a,b≥4 and r≥2 with 2r+2≤ab, the actual complex Specht multiplicity for shape (ab−r−2,r,2) equals the coefficient of q^(r−2) in (1−q) Gaussian(b−1,2) Gaussian(a+b−2,b). The proof gives a positive count by marked pairs of finite KOH trees and an elementary integer-pair rule when a=4. Its Lean formulation uses the actual induced representation of the imprimitive wreath subgroup and the actual Specht-Hom dimension.
2. **Local branching nonvanishing.** In an arbitrary-rank irreducible polynomial GL_m representation with the stated invariant positive Hermitian form, the root-power overlap for the Levis omitting axes zero and one has the stated nonzero factorial value for every admissible fixed-tail pair. The proof establishes the actual representation, Lie action, adjoints, highest lines, Weyl word, classical branching input, moment identity and finite-difference connection. It does not merely assume an unknown norm or representation bridge.

The branching theorem covers the first two omitted axes with the specified Borel and phases. It does not prove a weighted global cancellation theorem or a positive rule for arbitrary partition shapes. The formalized family does not settle the full problem. The separate auxiliary transversal and earlier GL3 research notes have no separate completed Lean package.

The source problem is Hegedüs–Madireddi, *Some Properties of the Generalized Foulkes Module*, arXiv:2110.01055v2, published in Algebras and Representation Theory 28 (2025), 1303–1314. Ian Xiao's *Bimodule String Diagrams and the Generalized Mackey Decomposition* supplies the Foulkes parabolic/intersection-matrix reduction. Unordered columns account for the block-permutation quotient beyond the parabolic base subgroup. KOH expansion/marking and Molev branching/Capelli inputs are classical, with exact attribution in the manuscripts and external-proof ledgers.

## Verification and review evidence

The native Lean workflow completed the two packages: [29 registered third-row items](../formalization-three-row/PROJECT.md) and [24 registered branching items](../formalization-branching/PROJECT.md). Each final coordinator accepted the actual compiled dependency graph. Native complete-library builds and final artifact axiom audits are retained in each package's `evidence/final-build.txt`, `evidence/final-library-axioms.lean`, `evidence/final-library-axioms.log` and per-item compile receipts. The [closeout evidence index](closeout-evidence.json) binds their current source, configuration and receipt hashes.

The [review coverage index](reviews/FINAL_COVERAGE.md) records two independent GPT-6.1 Sol/high endpoint reviews for all original endpoints, the three late Molev interfaces, and substantial additional support statements. The [exact native review bindings](reviews/native-endpoint-coverage.json) match the current saved translations. Supplemental connections bind the separately reviewed late interfaces to the actual registered modules. Ordinary internal proof decomposition is not counted as extra independent endpoint review.

The [final closed-import checks](reviews/final-reviewed-endpoints) independently instantiate every one of the 53 registered declarations at its exact reviewed theorem type, or check its exact reviewed definition value. They bind actual source and built-artifact hashes and verify axiom output. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`; no new mathematical axiom or `sorryAx` is admitted. This formal assurance remains relative to Lean's kernel, the pinned libraries and faithful modeling; the reviews address the English–Lean modeling boundary.

Both packages use Lean v4.36.0-rc2, Mathlib `048fffa1dbcd080d3058fab41d8c188168595c22` and TauCeti `b2350004c40546f72a9ed4f47921b94b9517174e`. Selected later quantum-minor proofs are attributed local compatibility adaptations from TauCeti `4015761eda3b1a2376b3fc5193ff0e3f5e4c707f`; they compile on the pinned stack, with retained source/license provenance. Two unused developer-only requirements were removed; native builds and audits were rerun without changing proof sources or pins. The historical parent configuration and unproved plans remain unchanged. [Build instructions](../README.md#build) target the two completed child packages.

The English manuscripts name Ian Xiao, cite his string-diagram paper and describe where its machinery enters. Their final metadata/status/disclosure changes preserve the mathematical proof bodies byte for byte; [editorial and PDF receipts](../english/final-manuscript-receipt.json) bind that fact. The [support appendix](../english/formalization-support.pdf) contains English statements and proofs for the substantial additional formalization inputs.

## Repairs made during formalization

These findings concern generated material and are not attributed to the original literature:

- The scalar Capelli candidate initially narrowed complex weights to integers and omitted ranks below two. The final proof preserves complex weights and arbitrary rank, with the implicit nonzero highest vector made explicit. Two fresh independent reviewers accepted the corrected endpoint.
- The left quantum-minor interface requires conversion uniformly for every D,i,u. The English was clarified to state that exact premise; two fresh reviewers accepted it.
- Generated quantum-minor comments gave the wrong equation locators. The corrected locators are Molev (2.35), (2.36) and Proposition 2.19/(2.38); the original (2.28) raising citation remains valid. The [source-bound record](research/branching-support/citation-locator-repair.json) distinguishes these corrections from source defects.
- The final dependency audit detected an undeclared direct coset-permutation supplier. The author repaired the Frobenius-characteristic bridge with the exact induction isomorphisms. Its endpoint was unchanged; affected consumers were recompiled and the coordinator accepted the final graph.
- An earlier optional choice-free map construction exceeded the article's requirements and remains unproved in the archived supplier plan. No waiver, assumption or proof credit is granted to it.

## Literature findings and research limits

The complete [consulted-literature report](research/LITERATURE_FINDINGS.md) includes all 32 records from the [version-bound ledger](research/literature-error-ledger.json): exact sources/locators, challenged claims, evidence or counterexamples, dispositions, corrections where known and actual reading limits. Historical uncertainty, dismissed concerns and duplicate independent records are preserved. These are not 32 distinct false theorems. No conclusion is extended to unread versions or to unaffected main theorems.

The directly relevant repeated-third-weight defect occurs in the inspected Dörfler–Ikenmeyer–Panova public preprints. A repeated weight-one monomial contributes [a] at q² rather than q. At a=b=4 and shape (11,3,2), the six weight counts 14,10,9,5,4,3 yield multiplicity one, while the printed individual formula gives three. The native package proves the counterexample and the symmetric error cancellation. The swapped comparison survives; the inaccessible publisher version is not adjudicated.

The full report also retains the Hegedüs–Madireddi parity/orientation/containment/trace/attribution findings; Langley–Remmel's indicator convention; Hai–Zhu's degree-order qualification; de Boeck–Paget–Wildon's generator bound; Reiner–Stanton's fixed-degree converse and character shift; Stucky's example sign; Afentoulidis–Almpanis's adjoint and kernel wording; Kimoto–Lee's discriminant and sign-case labels; Huang–Pandžić's inclusion; Paget–Wildon's irreducibility adjective; Friedman–Hanlon's boundary exception; Isaac–Werry–Gould's root indices and zero-channel qualification; Bowman–Paget–Wildon's indexing/cap/order/degree typos; the Gillespie–Rhoades conjecture counterexample; and Liu's transposition indices. The full records specify the scope and limits of each assessment. The conjecture counterexample is not presented as a false proved theorem.

Five independent GPT-6.1 Sol/high agents completed the requested final ten-minute literature pass without producing a concrete full proof route. Their [hash-bound reports](research/ten-minute-literature-pass/manifest.json) and [cutoff assessment](research/CUTOFF_REPORT.md) record the remaining mathematical gaps. The present closeout finishes the authorized partial-result formalization. It makes no worldwide novelty claim and no claim to accepted LeftToSolve solution credit.

Codex was used for ideation, proof development, drafting, review and Lean formalization. The Foulkes application uses machinery developed by Ian Xiao in the cited string-diagram paper. Ian Xiao takes full responsibility for correctness.
