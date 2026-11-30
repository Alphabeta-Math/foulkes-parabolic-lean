# Full-target proof obligations

The selected problem is the decomposition of the complex Foulkes module
\(F_b^a=\operatorname{Ind}_{S_a\wr S_b}^{S_{ab}}\mathbf1\), for arbitrary
\(a,b>3\), into Specht modules. No complete English proof or new Lean proof
of this target has been established. The final ten-minute literature pass ended without a concrete full proof path; the owner explicitly authorized native formalization of the strongest established partial results. Native Step 3 has resumed for those partials only.

For \(N=ab\) and \(\lambda\vdash N\), the desired integer is
\(m_\lambda(a,b)=\dim\operatorname{Hom}_{S_N}(S^\lambda,F_b^a)\).
A full solution needs a uniform, useful positive description of these integers,
with a proof for every allowed parameter and shape. Generic matrix rank,
character alternation, or an instance-computed elimination ideal does not
establish such a description. A Hall theorem alone would still leave the
construction of useful surviving objects to prove.

## Established reductions

1. The ordered parabolic base \(S_a^b\), followed by the top \(S_b\) quotient,
   identifies weight spaces with multisets of degree-\(a\) nonnegative column
   vectors. This is the precise use of Xiao's parabolic and generalized Mackey
   machinery. It supplies weight spaces, not their irreducible splitting.
2. Highest-weight multiplicities are the \(S_b\)-invariants of the balanced
   column-degree part of the flag-minor algebra. Standard monomial theory
   supplies a basis before the final invariants. That basis cannot in general
   be replaced by an \(S_b\)-permuted basis: weight \((ab-1,1)\) gives the
   nonzero standard \(S_b\)-representation with no invariants.
3. In the zero-weight formulation, literal GL permutation matrices and the
   canonical SL Weyl action must be distinguished. If
   \(V=\det^{-a}S_\lambda(\mathbb C^b)\), then
   \(m_\lambda(a,b)=\dim\operatorname{Hom}_{S_b}(\operatorname{sgn}^a,V_0)\).
   The small-representation Springer theorem does not cover arbitrary shapes.
4. Put \(r=N-\lambda_1\) and \(\kappa=(\lambda_2,\lambda_3,\ldots)\).
   The actual depth quotient \(Q_r(a,b)\) has \(S^\kappa\)-multiplicity
   \(m_{(N-r,\kappa)}(a,b)\), for the valid partitions in question. It has an
   explicit presentation by set-partitions of \([r]\) with block size at most
   \(a\) and at most \(b\) blocks. Relations sum all admissible insertions of
   one distinguished new vertex into a partition of the other vertices.
   These relations require a uniform Specht straightening theorem.
5. Equivalently, up to the row-orientation sign, this quotient is the top
   cohomology of the bounded-coloring chessboard complex modulo color
   permutations. The known ordinary-chessboard decomposition recovers the
   original multiplicities after taking wreath invariants; it does not
   evaluate those invariants.

The Pieri rule gives \(m_\lambda=0\) when \(\ell(\lambda)>b\). Thus high-row
unit-graph tests with \(b=4\) and seven or eight rows test a cancellation
mechanism in a known-zero case. They are not new nonzero decomposition cases.
There is no reduction exchanging \(a\) and \(b\) in arbitrary rank based on
an assumed Foulkes comparison or on two-variable Hermite reciprocity.

## Candidate cancellation route

For \(p\in S_k\), let \(V_p=V_{\lambda+p-\mathrm{id}}\), where
\(V=\operatorname{Sym}^b(\operatorname{Sym}^a\mathbb C^k)\). The unit graph
swaps consecutive permutation values and transfers one unit in one column.
The general subspace inequality

\[
 \sum_{p\text{ odd}}\dim U_p\ \leq\
 \sum_{q\text{ even}}\dim\Bigl(\sum_{p\sim q}E_{q,p}U_p\Bigr)
 \qquad(U_p\subseteq V_p)
\]

is unproved. It would imply an amplified injective supported map and hence
ordinary Hall inequalities. The compact compressed operator is injective
in rank at most three by the explicit commutator and positive-norm proof.
Single-permutation cuts also satisfy Hall in every rank by an SL2 norm
identity. Neither fact controls overlapping targets of several odd fibers.

Under the proposed lower-rank injectivity induction, the largest-value
parabolic reduction leaves at most two adjacent branching lines on each
irreducible coefficient module. Their direct unit coupling
usually vanishes. The unweighted first-two-omission root-power overlap now has
a complete English proof in arbitrary rank, accepted independently twice; see
`english/general-branching-overlap.tex`. This does not establish the required
weighted residual. In fact the universal leading weighted-corner nonvanishing
claim is false: highest weight (8,3,3,0) and weight (4,4,4,2) give weighted
coupling zero, while the unweighted overlap is 15552 and the full compact
operator remains invertible. A capacity-preserving global realization and
an intrinsic survivor rule remain unproved. No further open-ended search
is active after the owner-authorized cutoff.

## Tests every proposed global mechanism must survive

- At \(a=b=4\), the depth-five quotient is
  \(\mathbb C[\binom{[5]}2]/\mathbb C\sum_B B
  \cong S^{(4,1)}\oplus S^{(3,2)}\), of dimension nine. In particular
  \(m_{(11,5)}=0\) and \(m_{(11,3,2)}=1\). It has trace \(-1\) on a
  five-cycle, so it has neither a permutation nor a signed-permutation basis.
  An equivariant Morse argument concentrated in top degree cannot merely
  count ordinary oriented critical cells.
- Ordered-column equivariant cancellation cannot simply descend: negative
  fixed points can exist when there are no positive fixed points.
- Sorting columns after ordinary tensor-crystal operations breaks inverse
  operators. A coherent unit-cover crystal would already require symmetric
  chains in general Gaussian rectangle posets, beyond KOH positivity.
- Tight neighborhood closure does not imply closure under the GL action.
  A graph cut cannot be replaced by its generated submodule without charging
  for the additional neighbors.
- The bounds \(C^2\geq D_0^2\) and \(C^2\geq I\) proposed for the discarded
  Dirac block are false. Their counterexamples do not prove that \(C\) is
  singular.

Exact source locators, proof details, counterexamples and reading limits are
retained in the adjacent research reports and `literature-error-ledger.json`.
These are research obligations and established boundaries, not a completed
submission.
