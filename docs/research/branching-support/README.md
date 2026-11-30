# Verified local finite-difference support

`FiniteDifference.lean` proves the signed binomial evaluation of every polynomial of degree at most n over any commutative ring, in both sign conventions. The proof reuses Mathlib’s forward-difference theorems. `receipt.json` binds the actual compiled source, artifact, output and pinned environment.

This support proves the numerical finite-difference step from the English branching note. Native endpoint review and integration remain required; this is not a proof of the full branching or Foulkes theorem.
