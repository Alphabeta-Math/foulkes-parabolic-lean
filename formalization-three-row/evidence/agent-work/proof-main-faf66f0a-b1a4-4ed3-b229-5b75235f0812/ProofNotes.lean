/-
Alphabeta Math's column antisymmetrizer definition (lines 33–57) uses labels
in [1,n]. The proof constructs the order isomorphism i ↦ i - 1 and transports
both strict inequalities in an inversion pair. Mathlib's ordered-pair product
on Fin m gives one factor of -1 at each inversion. A permutation is injective,
so an increasing pair of labels cannot have equal images. The cardinality
of the mapped filter and invariance of sign under transport give the interval
formula. The empty label case uses the identity branch of step 3.1 of
Alphabeta Math's “Sign is a homomorphism”; label bounds give emptiness
directly, and the sign homomorphism sends the identity to 1.

Steps 3.1 and 4.1 of Alphabeta Math's “Polytabloid covariance and column sign”
give the left action and span stability. TauCeti realizes tabloids as left
translates of cosets of the shape's Young subgroup. Its relabelling theorem
and the permutation representation on the coset basis give the required
action. The signed column sum acts on the tabloid basis vector via the
group-algebra action. TauCeti's subrepresentation packages stability of the
span under relabelling, and the diagram cardinality identifies its acting
group with the permutations of Fin n.

Step 1.1 of Alphabeta Math's “Leading tabloid coefficient of a standard
polytabloid” uses the trivial row and column subgroup intersection. This
part applies to every tableau because rows and columns identify cells.
Equality of two column translates puts their quotient in both subgroups.
Consequently only the identity contributes to the original tabloid
coefficient, which is 1, and the polytabloid is nonzero over ℂ.
For n = 0, the proof uses the relabelling argument from step 5.1 of
“Polytabloid covariance and column sign.” A tableau exists and all label
permutations are trivial, so there is just one tableau. The trivial column
group gives the identity in the group algebra and the bare tabloid. The
span of that nonzero vector is identified with ℂ by its coordinate map.

The reviewed value uses the direct complex span, as the coordinator's
route specifies. The consumer statements specify TauCeti.spechtModuleℂ,
obtained by scalar extension of the rational polytabloid span.

The literature correction in Section 5 of Ian Xiao's article concerns the
NSF copy of Dörfler–Ikenmeyer–Panova (18 March 2020).
https://par.nsf.gov/servlets/purl/10173796
Proposition 4.5 (PDF p. 10) uses [a]_q for a repeated third-weight-one
monomial, whose second-weight contribution is ∑_{j=0}^{a-1} q^(2j).
Proposition 4.8 (PDF p. 12) propagates the individual coefficient error.
For a = b = 4 and shape (11,3,2), the counts in Lemma 3 order give
14 - 9 - 10 + 4 + 5 - 3 = 1, and the printed individual formula gives 3.
The article uses the corrected weight count. This definition uses the
polytabloid construction and the inversion sign.
-/
