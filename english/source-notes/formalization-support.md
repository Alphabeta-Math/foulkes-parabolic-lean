---
title: "Supporting lemmas for the Foulkes partial results"
author: "Ian Xiao"
date: "30 November 2026"
---

This companion appendix records the English statements and proofs of substantial
supporting lemmas in the Lean formalizations of the two companion notes on
three-row Foulkes counts and root-string branching nonvanishing. It does not assert a solution of the full Foulkes
problem. Exact proof sources, versions, compiler receipts and external Lean
provenance are recorded in the repository.

**AI disclosure.** Codex was used for ideation, proof development, drafting,
review and Lean formalization. The Foulkes application uses machinery developed
by me in *Bimodule String Diagrams and the Generalized Mackey Decomposition*
([paper and Lean sources](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean)).
The local branching and quantum-minor inputs are classical. I take full
responsibility for correctness.

# English statements for substantial formalization support

These are supporting results for the branching note, not a solution of the full
Foulkes problem. The endpoint reviews bind these statements to the actual
compiled Lean declarations. Ordinary internal calculations are omitted here.
Use the convention that a complex inner product is conjugate-linear in its first
argument. Matrix units act through the displayed Lie differential.

1. **Polynomial action of a root subgroup** (`branchingRootPolynomial`).
Let ρ be a rational complex representation of GL_r in the sense of the pinned
TauCeti `IsRationalRep` API, and let i ≠ j. There exist N > 1 and complex-linear
endomorphisms A_a, zero for all a ≥ N, such that, for every complex t,
ρ(I+tE_ij) = Σ_(a=0)^(N−1) t^a A_a.
Proof: the rational root-subgroup API supplies a finite endomorphism polynomial.
Extend its coefficient sequence by zero and pad the cutoff to be greater than one.
No finite-dimensionality hypothesis is added to this statement.

2. **Actual differential as the linear coefficient**
(`branchingRootLinearCoefficient`). Under the same rationality and root-index
hypotheses, any such polynomial expression with cutoff N > 1 has
A_1 = dρ(E_ij).
Proof: apply a complex-linear functional to the action on an arbitrary vector.
The differential of the resulting regular matrix coefficient at the identity
is its linear coefficient. The tangent/counit definition of the actual Lie
differential gives the other side. Linear functionals separate vectors, so the
endomorphisms agree. This is an identity with the actual differential, not a
choice of an unrelated operator called a derivative.

3. **Finite exponential for a transvection** (`branchingTransvectionExp`).
For this rational representation and i ≠ j, let D=dρ(E_ij). For every complex t,
tD is nilpotent and ρ(I+tE_ij) = exp(tD), where exp is the finite rational
exponential of a nilpotent endomorphism.
Proof: use ρ(I+(s+t)E_ij)=ρ(I+sE_ij)ρ(I+tE_ij) and the polynomial expression in
(1). Comparing coefficients after differentiation yields
(a+1)A_(a+1)=D A_a, with A_0=Id and A_1=D. Induction gives a! A_a=D^a.
The zero coefficients beyond the cutoff give nilpotence, and the polynomial is
therefore exactly the finite exponential. This proves the connection needed
between the group's Weyl word and the Lie-algebra word.

4. **The actual highest line for an arbitrary interlacing row**
(`branchingLeviHighestLineOfInterlaces`). Let m=n+2, n ≥ 0, and let ρ be an
irreducible rational complex representation of GL_m. Let γ be a weakly
decreasing integral weight and let v be a nonzero vector of full torus weight γ
fixed by every positive root subgroup. For any integral row μ of length m−1
interlacing γ, there is a nonzero vector w whose complex span is exactly the set
of all vectors of full torus weight
(Σ γ_i − Σ μ_j, μ_0, …, μ_(m−2)) annihilated by every E_ij with 0 < i < j < m.
The zero vector is included in this equality of subspaces.
Proof: apply the actual multiplicity-one GL_m-to-GL_(m−1) branching theorem to
the usual block Levi, then transport it by the cyclic permutation of coordinates.
The central scalar torus determines the omitted coordinate from the total
weight. Rationality and (3) identify the positive-root group and differential
conditions. Thus the resulting line belongs to the actual ambient module.

5. **Irreducible root-string moment and overlap formulas without group data**
(`irreducibleSuTwoMomentsAndOverlapLie`). Let V be a finite-dimensional complex
inner-product space with a complex-linear sl₂ action. Let E,F,H be the standard
operators, so [E,F]=H and [H,E]=2E, [H,F]=−2F, and assume E*=F. Put
W=exp(F)exp(−E)exp(F). Let S be an irreducible Lie submodule, let k be a natural
number, and let 0 ≠ v ∈ S satisfy Hv=kv. Then there exist a natural number r,
a Lie-module isomorphism e from the standard module V(k+2r) to S, and a complex
scalar c such that v=c u, where u=e(e_r). Here the standard module V(N) has
basis e_0,…,e_N with E e_i=i e_(i−1), F e_i=(N−i)e_(i+1), and
H e_i=(N−2i)e_i, with an out-of-range basis vector interpreted as zero. For every natural ℓ,

    ||F^ℓ u||² / ||u||² = (k+r)_(falling ℓ) (r+1)_(rising ℓ),
    <Wu,F^k u> / ||u||² = (−1)^r (k+r)!/r!.

All norms and the inner product are taken in the ambient V.
Proof: finite-dimensional complex sl₂ classification supplies the standard
module. Its weights force N=k+2r and put v on the line of e_r. Adjointness
computes the consecutive basis norms. Multiplying the consecutive factors gives
the first formula, including the vanishing factors above the bottom of the
string. The signed Weyl action on the standard basis gives the second formula.
The displayed isomorphism fixes the basis normalization used in both formulas.

6. **The moment identity under Lie-algebra and adjoint hypotheses alone**
(`suTwoMomentIdentityLie`). Let V,E,F,H,W satisfy the finite-dimensional Lie and
inner-product hypotheses of (5). For any natural k and any vector v, including
zero, with Hv=kv, define

    P_v(t)=Σ_(ℓ=0)^(dim(V)−1) ||F^ℓ v||² t^ℓ/(ℓ!)².

Then the full complex equality <Wv,F^k v> = P_v^(k)(−1) holds. No separate
SU(2) representation or group-differentiation hypothesis is needed in this
supporting form of the article's moment lemma.
Proof: finite-dimensional complete reducibility and E*=F split V into invariant
orthogonal irreducible subspaces. Indeed the adjoints of E,F,H preserve each
subspace, so its orthogonal complement is invariant too. Project v to these
subspaces; all nonzero components retain H-weight k. Apply (5) to each component.
The irreducible polynomial identity proved in the note turns its kth derivative
at −1 into the stated signed factorial overlap. Higher powers of F vanish, so
each sum can be padded to the ambient dimension. Orthogonality makes both the
squared norms and the pairings additive, giving the full complex identity.

The two finite-difference support statements are stated in English immediately
above their Lean declarations in `FiniteDifference.lean`; both generic endpoints
have separate independent translation reviews. The three Molev interfaces are
stated in the native plan with exact equation locators. The scalar interface
must retain complex weights, arbitrary rank, and a nonzero highest vector as
specified by the final reviewed endpoint. Quantum-minor adapters retain the
original source statements, licenses, revisions and declaration links in their
proof comments and external-proof ledger; kernel checking does not replace
endpoint-fidelity review.


# English statements of the quantum-minor support interfaces

These statements describe substantial interfaces in the compiled
`MolevCapelliRaiseLowerEvaluation.lean`. They are supporting results, not a
solution of the full Foulkes problem. All indices below are zero based.

Fix m=n+2 and a complex-linear Lie homomorphism D from gl_m to the algebra of
complex-linear endomorphisms of a complex vector space V. Put T_ab=D(E_ab),
h_j=T_jj−j Id, and A_ab(t)=T_ab+δ_ab t Id. Products of endomorphisms are written
in their ordinary algebra order: the rightmost factor acts first. V need not be
finite dimensional or nonzero.

For lists R,C of length k with entries in {0,…,m−1}, repetitions allowed, define

    Q(R,C;u)=Σ_(σ∈S_k) sign(σ) Π_(j=0,…,k−1) A_(R_(σ(j)),C_j)(u−j),
    Qrev(R,C;u)=Σ_(σ∈S_k) sign(σ) Π_(j=k−1,…,0) A_(R_j,C_(σ(j)))(u−j).

The first product is in increasing j order and the second in decreasing order.
Both empty products are Id. Let C_m(u)=Q((0,…,m−1),(0,…,m−1);u).

For i∈{0,…,m−2}, let C^i be the length-m list
(0,…,i−1,m−1,i,…,m−2). Set

    L_i(u)=Q((0,…,i),(0,…,i−1,m−1);u),
    R_i(u)=Q((i+1,…,m−1),(i,…,m−2);u).

For the next definitions a chain can be empty. Define the normalized lowerer
Z_i as the sum over all increasing chains i<s_1<…<s_a<m−1 of

    T_(s_1,i) T_(s_2,s_1) … T_(m−1,s_a)
       · Π_(j∈{i+1,…,m−2} outside the chain) (h_i−h_j).

Its empty-chain root product is T_(m−1,i). Define the raiser Y_i analogously,
using decreasing chains i>s_1>…>s_a≥0, root product
T_(i,s_1) T_(s_1,s_2) … T_(s_a,m−1), and complement {0,…,i−1}.
Its empty-chain root product is T_(i,m−1). Complement products are on the
RIGHT of the root words, in increasing complement-index order.

1. **Column and reversed-row quantum minors agree**
(`columnMinor_eq_rowMinor`). For every natural k, every R,C as above, and every
complex u, Q(R,C;u)=Qrev(R,C;u). No distinctness of the entries is assumed.
Proof: the matrix-unit brackets give adjacent-slot interchange identities.
Signed alternation extends these to permutations. Symmetrizing the unaltered
axis gives the same double signed sum on both sides; reversing its slots and
pairing adjacent shifts identifies the two sums. Cancel the nonzero complex
number k!. This also covers k=0.

2. **Moving the last column** (`move_capelli_column`, `CapelliMovedType`).
For every i and complex u,

    C_m(u)=(−1)^(m−1−i) Q((0,…,m−1),C^i;u).

Proof: adjacent column alternation moves the final column left by m−1−i slots.
The spectral shifts stay attached to their ordered product slots. Each adjacent
exchange contributes one minus sign.

For the remaining statements, μ is ANY integral row of length m−1 and v is any
vector, possibly zero, satisfying T_jj v=μ_j v for all j<m−1 and T_ab v=0 for
all 0≤a<b<m−1. Dominance of μ is not assumed in these support interfaces.
Put U_i=1−μ_i+i.

3. **Cutting the moved minor** (`cut_capelli_at_weight`, `CapelliCutType`).

    Q((0,…,m−1),C^i;U_i)v=L_i(U_i) R_i(−μ_i)v.

Proof: expand the moved column minor by its permutation assignments. Move each
root crossing the cut through its suffix. The positive Levi terms annihilate v,
and the diagonal eigenvalue at U_i eliminates the other crossing terms.
The surviving assignments split into the left and right blocks. The right block
begins after i+1 slots, so its parameter is U_i−(i+1)=−μ_i. The right block acts
first, as in the displayed product.

4. **Right minor is the literal lowerer** (`capelliRight`, `CapelliRightType`).

    R_i(−μ_i)v=Z_i v.

Proof: the surviving assignments form an increasing cycle through the cut;
the other indices are fixed. The cycle gives exactly the ordered lowerer root
word. The fixed complement supplies the shifted diagonal factors. Their signs
cancel the permutation sign, giving the literal path sum with no rescaling.

5. **Left minor is the literal raiser on the lowered vector**
(`left_capelli_normalization`, `CapelliLeftType`). Fix m and V. Assume a
UNIFORM conversion family: for every complex-linear matrix Lie action Dprime
on this V, every j∈{0,…,m−2}, and every complex u,

    Q_Dprime((0,…,j),(0,…,j−1,m−1);u)
      =Qrev_Dprime((0,…,j),(0,…,j−1,m−1);u).

Then for every D, every integral μ and vector v satisfying the stated Levi
weight and annihilation conditions, and every i∈{0,…,m−2},

    L_i(U_i)(Z_i v)=(−1)^i Y_i(Z_i v).

Proof: use (1) to order the left-minor word by decreasing rows. Positive roots
in the retained prefix annihilate Z_i v. The surviving assignments are the
descending chains of the literal raiser. On the lowered vector the i-th weight
is μ_i−1; the complement's eigenvalues are therefore the negatives of the
raiser's shifted diagonal factors. Combining the cycle and complement signs
gives (−1)^i. The separately compiled (1) supplies the only displayed additional
input in this theorem's Lean signature.

Combining (2)–(5) gives C_m(U_i)v=(−1)^(m−1)Y_i Z_i v, the evaluation endpoint.
The exact standalone endpoint is separately bound to its two independent
reviews through `EvaluationReviewedConnection.lean`.

Source conventions: Molev, arXiv:math/0211289v2, (2.9)–(2.10), (2.21), (2.25),
(2.35)–(2.36), and Proposition2.19/(2.38). The reversed product here is the
precise convention proved in the Lean interface, rather than an implicit change
of factor order. References to (2.26)–(2.28) as quantum-minor definitions in
intermediate generated notes were corrected in the consolidated proof; those
numbers instead concern spanning, basis vectors, and the raising coefficient.

# Three classical Molev interfaces

This section uses the original source's ONE-BASED index convention; the
compiled translations use the corresponding zero-based indices. The lowerer
and evaluation interfaces have m=n+2. The scalar interface allows any natural
rank m and complex highest weights; the full determinant at rank zero is Id.
The highest vector in the scalar interface is nonzero. The lowerer and
evaluation interfaces concern every vector satisfying the stated eigenvalue
and annihilation equations, including zero.

## MolevNormalizedLowererHighestness

Let E_ab be the matrix-unit action of gl_m on a complex module. Use one-based coordinates and the upper-left gl_(m−1) Levi. Let v be a simultaneous Levi diagonal eigenvector of integral weight μ and satisfy E_ab v=0 for 1≤a<b<m. For every 1≤i<m, the explicit lowering operator z_(m,i) of (2.10) satisfies E_ab z_(m,i) v=0 for every 1≤a<b<m. In z_(m,i), each increasing chain i<i₁<⋯<i_s<m gives the ordered root product E_(i₁,i) E_(i₂,i₁) ⋯ E_(m,i_s), with E_(m,i) for the empty chain, multiplied on the right by ∏_(j in the complementary subset of {i+1,…,m−1})(h_i−h_j), where h_j=E_jj−j+1. Sum over all chains.

Proof: commute each adjacent positive Levi root through the literal path sum. Pair paths differing by the adjacent intermediate index; their root commutators cancel the difference of shifted diagonal factors. Brackets of adjacent roots give every positive Levi root.

## MolevCapelliScalarAction

Let E_ab be the matrix-unit action of gl_m on a complex module generated by a highest-weight vector v_top of weight γ in the usual order. Generation means that any linear subspace containing v_top and stable under every E_ab is the whole module. For scalar u, define C_m(u) as the sum over permutations σ of sgn(σ) times the product, in increasing column order j=1,…,m, of E_(σ(j),j)+(u−j+1)δ_(σ(j),j)·1. Then C_m(u) v = (∏_(j=1)^m (u+γ_j−j+1)) v for every v and u.

Proof: the matrix-unit commutation relations make the column determinant commute with every matrix unit. On the top vector, the increasing-column expansion reduces to the diagonal product. The eigenspace for that scalar contains top and is invariant under every matrix unit, so cyclic generation makes it the whole module. The empty-rank case is immediate.

## MolevCapelliRaiseLowerEvaluation

Use the column-ordered C_m(u) of (2.21) and the explicit z_(i,m), z_(m,i) of (2.9) and (2.10), with the complementary shifted diagonal factors on the right. Let v be a highest vector for the upper-left gl_(m−1) Levi, with weakly decreasing integral diagonal row μ. For each 1≤i<m put U_i=1−(μ_i−i+1). Then C_m(U_i) v = (−1)^(m−1) z_(i,m) z_(m,i) v. Substituting U_i uses the diagonal weight of v and corresponds to the coefficients-left convention of (2.25).

Proof: the moved-column, cut, right-minor and left-minor identities above give the evaluation. Their signs multiply to (−1)^(m−1). Dominance is retained as part of this interface, although the displayed minor normalization lemmas require only the stated integral weight equations.

# The one-step KOH identity used in the tree expansion

This is the substantial `KohExpansionProof.rootIdentity` interface in the
compiled KOH-tree proof. Gaussian polynomials here have coefficients in the
rational numbers and are defined by the q-Pascal recursion specified in the main
article and the Lean module.

Let n and k be natural numbers, with k ≥ 2. For a partition μ of k, let μ'_h be
the number of its parts at least h, let m_j be the multiplicity of part j, and let
J be its set of distinct part sizes. Define the integer widths and natural shift

    c_j=(n+2)j−2 Σ_(h=1)^j μ'_h,
    β(μ)=Σ_(h=1)^k μ'_h(μ'_h−1).

Let Valid(n,k) consist of the partitions μ of k for which c_j ≥ 0 for every
j∈J. Then

    Gaussian(n+k,k)
      =Σ_(μ∈Valid(n,k)) q^β(μ) Π_(j∈J) Gaussian(c_j+m_j,m_j).

Only the distinct positive part sizes occur in the product. In the Lean
statement, c_j is cast from its integer width to a natural number after the
validity condition; that cast is exact. No positivity assumption on n is made,
and no integral width is silently truncated inside the validity test.

English proof input: this is the classical KOH identity in Pak, Panova and
Swanson, arXiv:2511.02312v3, §3.1, Theorem3.1, equation(7), using the convention
that a Gaussian outside its rectangle range is zero. Its shift 2b(μ) equals
β(μ), by counting pairs of boxes in the same column. A part size absent from μ
has m_j=0 and contributes one, so the infinite product written there is exactly
the finite product over J. Terms with negative width contribute zero and may be
omitted. This gives the displayed finite sum.

The Lean file also supplies a local proof: it constructs a rank-preserving
bijection between bounded histograms and valid partition configurations with
bounded multisets of riggings. It identifies the histogram rank polynomial with
the literal q-Pascal Gaussian, and each rigging's rank polynomial with its
corresponding smaller Gaussian. Finite sums over configurations then give the
formula. This is a proof of the unconditional interface, not an assumption of
that formula in the final tree theorem.

The tree expansion follows by applying this identity recursively. Each child's
second parameter is a positive part multiplicity at most k. Equality to k is
possible only for a partition consisting of k ones; then its first parameter
strictly decreases when k ≥ 2. Thus the lexicographic pair (k,n) decreases at
every recursive child. The base k=1 is the unique leaf. The identity
2β(μ)+Σ_(j∈J)c_j m_j=nk yields the nonnegative integral shift and the common
center after recursion. This explains the finite-tree statement already given
and reviewed in the main article.

Source: I. Pak, G. Panova and J. P. Swanson, *A combinatorial interpretation for
certain plethysm and Kronecker coefficients*, arXiv:2511.02312v3, 27 July2026,
§3.1, Theorem3.1/(7), Definition3.2, and Proposition3.4. This is an established
input to the partial result, not a claim to solve the full Foulkes problem.


# Generic finite-difference support

Let R be any commutative ring, P a polynomial over R, and n a natural number
such that the natural degree of P is at most n. Write [X^n]P for its nth
coefficient and evaluate natural integers by the canonical map into R. Then

    Σ_(i=0)^n (−1)^(n−i) choose(n,i) P(i) = n! [X^n]P,
    Σ_(i=0)^n (−1)^i choose(n,i) P(i) = (−1)^n n! [X^n]P.

The first statement is `FoulkesBranchingProbe.signed_binomial_eval`, and the
second is `FoulkesBranchingProbe.alternating_binomial_eval`.

Proof: expand the nth forward difference at zero by the binomial theorem for
the shift operator. Its value is zero on all powers below n and n! on X^n,
so it is n! times the coefficient of X^n on P. This argument uses no division
and is valid even when R has positive characteristic or is the zero ring.
For i between zero and n, the signs satisfy
(−1)^(n−i)=(−1)^n(−1)^i. Multiplying the first identity by (−1)^n gives the second.

# Sources

- A. I. Molev, *Gelfand–Tsetlin bases for classical Lie algebras*,
  [arXiv:math/0211289v2](https://arxiv.org/abs/math/0211289v2).
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22),
  pinned revision 048fffa1dbcd080d3058fab41d8c188168595c22.
- [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/b2350004c40546f72a9ed4f47921b94b9517174e),
  pinned dependency b2350004c40546f72a9ed4f47921b94b9517174e;
  attributed local quantum-minor adaptations also use revision
  [4015761](https://github.com/TauCetiProject/TauCeti/tree/4015761eda3b1a2376b3fc5193ff0e3f5e4c707f).
  The native external-proof ledger records exact declarations, licenses and uses.
- Ian Xiao, *Bimodule String Diagrams and the Generalized Mackey Decomposition*,
  [paper and Lean sources](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean).
