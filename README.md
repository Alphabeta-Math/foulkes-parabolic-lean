# Foulkes modules and parabolic Mackey methods

Research by **Ian Xiao (Alphabeta-Math)** on [LeftToSolve arxiv-2110.01055](https://lefttosolve.com/p/arxiv-2110.01055).

**The full uniform Specht-decomposition problem is not solved. There is no complete English or Lean proof of a rule covering every partition shape.**

For integers a,b>3, the target is a uniform positive combinatorial description of the Specht multiplicities in the permutation module on unordered partitions into b blocks of size a, equivalently induction of the trivial representation from S_a wreath S_b to S_ab. Known signed formulas and finite-case algorithms do not settle this target.

## Current partial English result

**[Read the five-page proof draft](english/three-row-two.pdf)** · [LaTeX](english/three-row-two.tex) · [Two independent English reviews](docs/reviews/english-three-row-20261130).

For partitions (ab-r-2,r,2), the proof gives an exact Gaussian-product coefficient formula and a positive count of pairs of marked KOH trees. For a=4 it gives an elementary count of integer pairs. Two independent GPT-6.1 Sol/high reviewers accepted the repaired English proof. They both caught a missing nonleaf condition in the original tree definition; the original input, repair and final hash-bound decisions are preserved.

This is a partial-family theorem. **Lean translation and proof of these new endpoints have not started. Worldwide novelty is unconfirmed.** The existing KOH and marking theorems are attributed to Pak, Panova and Swanson. The record identifies a concrete counting error in individual formulas of the inspected 2020 Dörfler–Ikenmeyer–Panova preprint; its comparison formula survives the error, and the inaccessible publisher version is not adjudicated.

The [auxiliary transversal-restriction draft](english/transversal-restriction.pdf), with [LaTeX](english/transversal-restriction.tex), treats a structural component of the source Question15. It retains smaller plethysms and Kronecker coefficients; its prior-art and formalization work is unfinished.

## Reused machinery and native workflow

The methods use Ian Xiao's [Bimodule String Diagrams and the Generalized Mackey Decomposition](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean), particularly generalized Mackey decomposition and parabolic intersection/double-coset matrices. The base S_a^b is parabolic. The full wreath subgroup has an additional block-permutation quotient; unordered matrix columns account for that quotient in the weight-count argument.

Native Lean workflow **Steps1–2 completed prerequisite planning** for the original article:16 source results and16 planned items. It has zero translated or newly proved items. [PROJECT.md](PROJECT.md), [DEPENDENCIES.md](DEPENDENCIES.md), [state.json](state.json) and [native evidence](evidence) preserve that plan. This plan concerns established original-article prerequisites; it is distinct from the separate partial-family English derivation.

[Exact supplier inventory](docs/research/lean-supplier-inventory.json) records cached Mathlib APIs and four successfully imported owner results with standard axioms only. Current TauCeti supplies additional Specht/wreath theory on Lean4.37; those external sources were inspected but not locally compiled or audited here. The native inventory also records older representation-library candidates. Neither source inspection nor CI status grants a new local proof. Future Step3 endpoint translations require two independent reviewers before proof authoring.

## Evidence and sources

- [Research status and remaining mathematical gap](research-status.json)
- [Open-status review](sources/open-status.json)
- [Literature errors, corrections and reading limits](docs/research/literature-error-ledger.json)
- [Independent exploration reports](docs/research)
- [Reproducible finite checks](experiments/REPRODUCE.txt)

Primary source: P. Hegedüs and S. P. Madireddi, *Some Properties of the Generalized Foulkes Module*, Algebras and Representation Theory28 (2025),1303–1314; [DOI](https://doi.org/10.1007/s10468-025-10359-0), [arXiv v2](https://arxiv.org/abs/2110.01055v2). The draft bibliography includes the exact source and positive-tree results used.

Codex was used for ideation and planning the Lean formalization. The proofs use machinery developed by Ian Xiao in the cited string-diagram paper. Ian Xiao takes full responsibility for correctness. This is an unfinished research repository; no proof submission or accepted-proof credit is claimed.
