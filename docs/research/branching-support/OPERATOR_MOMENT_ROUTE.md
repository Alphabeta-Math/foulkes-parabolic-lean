# Optional operator route for the SU2 moment identity

This is English proof-route support, not registered Lean credit. It preserves the article's component calculation and Vandermonde evaluation while moving the Hermitian pairing after the direct-sum argument.

Use the finite-dimensional sl2 module, adjoint E,F and weight-k vector v of the article's moment lemma. Classification makes E,F nilpotent. Put W=exp(F) exp(-E) exp(F) and Wdagger=exp(E) exp(-F) exp(E). Adjointness of E and F and their finite exponential sums imply <Wx,y>=<x,Wdagger y>.

Choose any finite cutoff N large enough that F^N=0 and define the operator

    T = Wdagger F^k
        - sum_{ell=k}^{N-1} (-1)^(ell-k)/(ell! (ell-k)!) E^ell F^ell.

The intended operator statement is T v=0 whenever H v=k v. Prove it before pairing. An invariant direct sum supplied by the already proved finite-dimensional sl2 classification suffices. Its component projections commute with E,F,H and their finite exponential words, so weight-k vectors project to weight-k vectors. Orthogonality of the decomposition is not needed for this operator argument.

In a simple component with a weight-k line, write the highest weight as k+2r, r>=0, and use u=x0^(k+r)x1^r in the symmetric-power model. The explicit lowering/raising actions give

    E^ell F^ell u = (k+r)_fall(ell) (r+1)_rise(ell) u,
    Wdagger F^k u = (-1)^r (k+r)!/r! u.

The second identity uses the inverse Weyl matrix on this model: x0 maps to -x1 and x1 maps to x0. The article's irreducible moment-polynomial identity and its kth derivative at -1 show that the finite operator sum has exactly the same scalar. A simple component without weight k contributes zero. Therefore T annihilates the weight-k subspace of the complete direct sum and hence v itself.

Finally pair T v=0 with v. The adjoint identities give

    <v,Wdagger F^k v> = <Wv,F^k v>,
    <v,E^ell F^ell v> = <F^ell v,F^ell v>.

The coefficients in T are precisely the coefficients obtained by differentiating the moment polynomial k times at -1. This proves the complete complex pairing identity. No sum of squared norms of nonorthogonal components is asserted. The original positive Hermitian hypotheses and nilpotence consequences remain available; none is replaced by an unknown identity.

The coordinator can use either this operator proof or the article's orthogonal-component argument, whichever has the shortest verified Lean connection. Standard-model calculations still need their actual checked Lean proofs. This route does not establish weighted global cancellation or the full Foulkes problem.
