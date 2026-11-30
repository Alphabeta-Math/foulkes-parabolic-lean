# A direct adjoint route to the branching norm formula

This is a complete English local derivation for the partial branching formalization, not a registered Lean proof or a full Foulkes solution. Use the actual common Molev construction in the accepted BranchingRaisingCoefficient and BranchingSquaredNorm translations. Coordinates below are the rotated one-based coordinates (1,...,m−1,0), so F=E_{1m}. The fixed tail and the positive Hermitian form are exactly those of the English article. Write N_B=<xi_B,xi_B>.

Let Z=z_{m1} be the first lowering operator in that explicit construction. Its summand with empty intermediate chain is

    E_{m1} product_{j=2}^{m-1}(h_1-h_j),   h_i=E_{ii}-i+1.

Every summand with a nonempty increasing chain 1<i_1<...<i_s<m begins on the LEFT with E_{i_1,1}, followed by the remaining path operators and then the Cartan factors. The accepted Lean translations use this order.

For gamma_1 <= B < gamma_0, the definition of the vectors gives

    Z xi_{B+1}=xi_B.

Indeed their only different exponent is the first lowering exponent, gamma_0−B versus gamma_0−(B+1), and this factor is leftmost. No commutation with the other lowering operators is needed.

Pair this equality with xi_B in the first argument. For a nonempty path, adjointness moves its leftmost E_{i_1,1} onto xi_B as E_{1,i_1}; that annihilates xi_B because it is Levi-highest. Thus all nonempty-chain summands vanish in the pairing. On xi_{B+1}, the Cartan product in the empty-chain term is the real scalar

    C_B=product_{j=2}^{m-1}(B-c_j+j).

Consequently, using E_{m1}=F* and the already planned raising theorem F xi_B=A_B xi_{B+1},

    N_B = <xi_B,Z xi_{B+1}>
        = C_B <xi_B,E_{m1}xi_{B+1}>
        = C_B <F xi_B,xi_{B+1}>
        = A_B C_B N_{B+1}.

The convention is conjugate linear in the first argument. A_B is a real integer, so its conjugate is itself. Interlacing and B<gamma_0 make A_B and C_B positive, and the raising theorem supplies nonzero xi_B and xi_{B+1}. Therefore

    N_{B+1}/N_B=1/(A_B C_B),
    ||F xi_B||^2/N_B=A_B/C_B.

These are exactly the adjacent and root-step ratios in BranchingStepNormRatio, obtained without assuming BranchingSquaredNorm.

To recover the complete squared-norm formula, put

    D_B = product_{i=1}^{m-1}(B-gamma_i+i-1)!
          product_{j=2}^{m-1}(B-c_j+j-1)!,
    T_B = N_B D_B/(gamma_0-B)!.

All factorial arguments are nonnegative. Factorial recursion gives

    D_{B+1}/D_B = [A_B/(gamma_0-B)] C_B,
    (gamma_0-B)!/(gamma_0-B-1)! = gamma_0-B.

Together with the adjacent norm ratio, these show T_{B+1}=T_B. Finite induction on B−gamma_1 gives T_B=K, where

    K = N_{gamma_1} D_{gamma_1}/(gamma_0-gamma_1)! > 0.

Rearranging yields precisely the article's equation (2), with one positive K independent of B. This also works in rank two: the products defining C_B and the second part of D_B are empty.

## Proposed native dependency repair

The continuing coordinator should verify the exact operator/list/finite-index connections. If accepted, remove BranchingSquaredNorm from the prerequisites of BranchingStepNormRatio; route the latter from BranchingRaisingCoefficient and this local adjoint calculation. Then route BranchingSquaredNorm from the adjacent ratio and factorial telescoping. This preserves every original English endpoint and avoids a dependency cycle. No source promise, representation hypothesis, norm identity, or proof gate is waived. Local helper declarations or substantial additional prerequisites remain subject to the ordinary native compilation/axiom checks and the owner's English–Lean endpoint-review requirement.

The unchanged English article cites Molev, arXiv:math/0211289v2, equation(2.10), Lemma2.13 and Proposition2.4. This note uses the explicit lowering construction and raising formula already selected there. It records an independently derived local formalization route, not a claim to have re-read every step of Molev's norm proof.

An equally valid graph arrangement, already used in the coordinator's first draft, proves the adjoint recurrence locally inside BranchingSquaredNorm using BranchingRaisingCoefficient. It then keeps the original BranchingStepNormRatio dependency on BranchingSquaredNorm and obtains the ratios from that recurrence or the resulting factorial formula. Only the existing known-ID dependency RaisingCoefficient -> SquaredNorm is added. This arrangement needs neither an edge removal nor a new standalone item, and is compatible with the native graph controls. The mathematical shortcut is the adjoint recurrence; the proposed edge reversal above is optional rather than an owner requirement.

Normalization constant for the exact reviewed norm statement: no tail-base formula is required. Write U(B) for its two products of denominator factorials, and N(B)=Re(form(xi_B,xi_B)). Define K=N(gamma_0)*U(gamma_0)>0. The exact target asks only for existence of this positive K, independent of B. From N(B)=A_B*C_B*N(B+1), use U(B+1)=A_B*C_B*U(B)/(gamma_0-B) when B<gamma_0, and descend from B=gamma_0. This gives N(B)=K*(gamma_0-B)!/U(B). Do not assume N(gamma_0)=1: the canonical tail-lowered vector need not be unit. Every factorial argument is nonnegative at B>=gamma_1 by interlacing. This is route explanation, not a new Lean supplier.
