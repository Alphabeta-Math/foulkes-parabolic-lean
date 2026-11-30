# English statements for substantial formalization support

These are supporting results for the branching note, not a solution of the full
Foulkes problem. The final endpoint review must bind this text to the actual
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
