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
