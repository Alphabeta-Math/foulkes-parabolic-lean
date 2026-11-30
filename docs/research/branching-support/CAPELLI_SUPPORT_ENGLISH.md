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
