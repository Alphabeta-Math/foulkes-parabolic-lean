# Foulkes modules and parabolic Mackey methods

## AI usage disclaimer

All proof ideas are generated with the assistance of Codex and GPT-6.1 Sol, using theories developed in [Bimodule String Diagrams and the Generalized Mackey Decomposition](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean).

**✓ Lean verified**: two main partial results; auxiliary English-only calculations retain their stated scope.

Research by **Ian Xiao (Alphabeta-Math)** on [the general Foulkes-module decomposition problem](https://lefttosolve.com/p/arxiv-2110.01055).

The full problem remains open: give a uniform positive combinatorial rule for every Specht multiplicity in the permutation module on unordered partitions into b blocks of size a, for arbitrary a,b>3. This repository establishes two partial results with English proofs and Lean formalizations.

**[Read the combined article](english/foulkes-partial-results.pdf)** · [Self-contained LaTeX](english/foulkes-partial-results.tex)

One article contains all five former documents, with a shared abstract, contents page and bibliography:

| Chapter | Content | Lean coverage |
| --- | --- | --- |
| 1 | Positive counts for shapes (ab−r−2,r,2), a,b≥4 and 2≤r with 2r+2≤ab | [Third-row-two](formalization-three-row) — 29 registered items |
| 2 | Nonzero root-power overlap for the first-two-omission Levis in arbitrary-rank polynomial GL_m irreducibles | [Branching](formalization-branching) — 24 registered items |
| 3 | Substantial supporting lemmas and their English proofs | Reviewed support declarations in the two packages |
| 4 | Earlier rank-three harmonic-projection calculation | Separate construction not formalized |
| 5 | Auxiliary transversal Mackey component | English derivation; separate formalization/prior-art work unfinished |

The first result identifies the multiplicity with the coefficient of q^(r−2) in (1−q) Gaussian(b−1,2) Gaussian(a+b−2,b), then gives a positive count using marked KOH trees. At a=4 it gives an elementary integer-pair count. It uses the actual induced representation and Specht-Hom multiplicity. The second result evaluates an unweighted local pairing by a nonzero factorial formula; it does not establish the weighted cancellation needed for the full problem.

The main English proofs each received two independent English reviews. Lean endpoints and important additional standalone support statements received two independent GPT-6.1 Sol/high translation reviews. Native compilation, axiom checks and dependency verification supply the formal proof evidence. See the [final report](docs/FINAL_REPORT.md), [review coverage](docs/reviews/FINAL_COVERAGE.md), and [closed-import endpoint checks](docs/reviews/final-reviewed-endpoints).

## Reused machinery

The Foulkes weight-orbit reduction uses Ian Xiao's [Bimodule String Diagrams and the Generalized Mackey Decomposition](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean), particularly parabolic intersections and double-coset matrices. The base S_a^b is parabolic; the additional block-permutation quotient of the wreath subgroup is handled by unordered matrix columns. The branching norm and quantum-minor inputs are classical, with exact source and adaptation provenance in each package's external-proof ledger.

## Build

Build the combined article with `./tools/build-english.sh` (Python 3, LuaLaTeX, Nimbus Roman and DejaVu Sans Mono fonts and the TeX packages named in its preamble). It regenerates the self-contained LaTeX from the [preserved source notes](english/source-notes) and compiles the single PDF. The [consolidation receipt](english/consolidation-receipt.json) verifies preservation of all five mathematical bodies and binds the PDF/build log. Original standalone PDFs remain in Git history; current `english/` contains one article PDF.

Install [elan](https://github.com/leanprover/elan), clone this repository, then run:

```bash
./tools/build-partials.sh --bootstrap
```

For an already provisioned checkout, use `./tools/build-partials.sh`. The script builds the two child packages sequentially. Both pin Lean `v4.36.0-rc2`, Mathlib `048fffa1dbcd080d3058fab41d8c188168595c22`, and TauCeti `b2350004c40546f72a9ed4f47921b94b9517174e`. Their dependency manifests contain no developer-only path requirements. The separate historical root Lake package is not the build entrypoint for these partial results.

Each package contains `PROJECT.md`, `DEPENDENCIES.md`, `proof-graph.json`, `EXTERNAL_PROOFS.md`, reviewed translations and compiler evidence. Final axiom audits allow only Lean's standard `propext`, `Classical.choice` and `Quot.sound`. To repeat the additional exact-statement connections after building, run `python3 workflow/check-reviewed-endpoints.py`.

## Research record

- [Final outcome, validation and limitations](docs/FINAL_REPORT.md)
- [Research status](research-status.json) and [open-status review](sources/open-status.json)
- [All consulted-literature findings and reading limits](docs/research/LITERATURE_FINDINGS.md), with the [complete ledger](docs/research/literature-error-ledger.json)
- [Final ten-minute literature pass](docs/research/ten-minute-literature-pass/manifest.json) and [research cutoff](docs/research/CUTOFF_REPORT.md)
- [Exploration reports](docs/research) and [finite checks](experiments/REPRODUCE.txt)

The original [16-item full-target prerequisite plan](state.json) and the [initial partial-result supplier plan](formalization/state.json) remain incomplete historical records, distinct from the two completed child packages. The optional choice-free map construction in the initial supplier plan is unproved and earns no proof credit. Chapters 4–5 of the combined article preserve the earlier GL3 calculation and auxiliary transversal derivation, without a separate completed Lean package.

Primary problem source: P. Hegedüs and S. P. Madireddi, *Some Properties of the Generalized Foulkes Module*, Algebras and Representation Theory 28 (2025), 1303–1314; [DOI](https://doi.org/10.1007/s10468-025-10359-0), [arXiv v2](https://arxiv.org/abs/2110.01055v2). The article bibliographies identify the exact positive-tree and classical branching inputs. No worldwide novelty or accepted LeftToSolve credit is asserted.

Codex was used for ideation, proof development, drafting, review and Lean formalization. The Foulkes application uses machinery developed by Ian Xiao in the cited string-diagram paper. Ian Xiao takes full responsibility for correctness.

## English disclosure revision

The [editorial revision receipt](publication/ai-usage-disclaimer/simple-status-revision.json) records the current PDF and source hashes. The mathematical bodies and all tracked Lean sources are unchanged. Earlier review, build and publication hashes describe their historical snapshots.
