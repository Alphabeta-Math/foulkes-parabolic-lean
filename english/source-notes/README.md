# Preserved source notes

The current article is [Foulkes Modules: Positive Counts and Parabolic Branching](../foulkes-partial-results.pdf), with [self-contained LaTeX](../foulkes-partial-results.tex). These source notes are retained solely as inputs and provenance for that combined article; they are not additional current articles.

`tools/combine-english.py` extracts all five source bodies, prefixes local LaTeX labels and references to avoid collisions, and assembles one title, abstract, contents page and bibliography. `english/consolidation-receipt.json` binds every original source and verifies that the transformation of each preserved mathematical body is reversible.

The five earlier standalone PDFs were removed from the current `english/` directory. Their exact versions remain available at [revision 8c2506a](https://github.com/Alphabeta-Math/foulkes-parabolic-lean/tree/8c2506a670c2ed0d2dbfd2718571ab89700bc887/english). The review snapshot under `docs/reviews/` remains immutable evidence.

The JSON receipts in this directory are historical records of the separate documents before consolidation. Their original `english/...` paths and hashes refer to that earlier revision. Source files have been moved here byte for byte. Review decisions and native Lean evidence have not been rewritten. The current document/build receipt is `../consolidation-receipt.json`.

The two principal results retain their completed Lean packages. The earlier GL3 harmonic construction and auxiliary transversal derivation retain their original research status and do not gain formalization credit through consolidation.
