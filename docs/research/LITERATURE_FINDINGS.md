# Consulted-literature findings and reading limits

This report preserves all 32 records in the version-bound [ledger](literature-error-ledger.json), including historical, dismissed and duplicate independent records. These are not 32 distinct false theorems. Each conclusion is limited to the actual source/version inspected; local temporary paths identify retained reading evidence and are not public download links. Generated proof or translation repairs are recorded separately in the [closeout report](../FINAL_REPORT.md).

The two repeated-third-weight records describe the same defect. The inspected individual coefficient formulas fail, but the symmetric error cancels in the swapped comparison. No claim is made about the inaccessible publisher version. The original Dent concern and its later primary-source disposition are both retained. A counterexample to a conjecture is not a false proved theorem.

## 1. HM: parity restriction

**status:** confirmed

**source:** arXiv:2110.01055v2, Introduction p.1; published 2025 article p.1304, first displayed decomposition

**claim:** F^a_2 is the sum of every Specht S^lambda with lambda having at most two rows.

**counterexample:** At a=2 the unordered two-block partition module F^2_2 has dimension4!/(2!^2*2!)=3. The displayed sum includes S^(4), S^(3,1), S^(2,2) of dimensions1,3,2, totaling6.

**correction:** Only even-row two-row partitions occur: F^a_2 = sum_{r=0}^{floor(a/2)} S^(2a-2r,2r).

**affectedScope:** Known small-parameter introductory formula, not the general open decomposition problem. Do not import the printed formula.

## 2. HM: embedding orientation

**status:** confirmed

**source:** arXiv:2110.01055v2, Introduction p.1; published 2025 article p.1304, paragraph following the first decomposition

**claim:** For a<=b, F^a_b embeds into F^b_a.

**counterexample:** With the paper definition, a=2,b=3 gives dim F^2_3=6!/(2!^3*3!)=15 and dim F^3_2=6!/(3!^2*2!)=10. An injection from the former into the latter cannot exist.

**correction:** The usual Foulkes conjecture in this notation has F^b_a embedding into F^a_b for a<=b. This comparison conjecture is distinct from the selected general decomposition problem.

**affectedScope:** Introductory comparison-conjecture direction; no effect on the module definition or the identified decomposition problem.

## 3. Langley–Remmel: indicator convention

**status:** confirmed

**source:** Langley–Remmel, EJC11(2004)#R11 p2, displayed indicator definition and following basis/Frobenius assertions

**exact passage:** χ(A)={0 if A is true; 1 if A is false}.

**claim:** Defines 1_λ(σ)=χ(σ∈C_λ), then asserts these form a basis and F(1_λ)=p_λ/z_λ with irreducible characters mapping to Schur functions.

**counterexample:** For n=1 the only class is all S1, hence printed 1_(1) is the zero function. It cannot form a basis, and no linear map sends it to p1≠0. For n=2 the sign character equals printed 1_(2)−1_(1,1), so the printed map gives (p2−p1²)/2=−s_(1,1), contradicting the asserted Frobenius property.

**verification:** Inspected the original PDF page visually, not only extracted text.

**correction:** Swap the0 and1 in the indicator definition.

**affectedScope:** Introductory convention; no inference that the main hook/near-hook formulas are false.

**local pdf:** /tmp/lts-next-problem-20261130/langley.pdf

**visual evidence:** /tmp/lts-next-problem-20261130/langley-verify.png

## 4. HM: rectangular containment

**status:** confirmed_minor_clarification_defect

**source:** HM arXivv2 p1 paragraph defining Ω_k

**exact passage:** all parts are of size less than or equal to a

**claim:** The parenthetical gives this as equivalent to being a subpartition of (a^b), without mentioning length≤b.

**counterexample:** a=b=2,k=3: (1,1,1) has all parts≤2 but is not contained in (2,2) and cannot describe intersections of three marked letters with only two blocks.

**correction:** Require both largest part≤a and length≤b.

**affectedScope:** Keep subpartition as the actual definition. If larger index set is intended, impossible types contribute zero, so this does not by itself invalidate the orbit decomposition.

## 5. HM: Dent attribution, historical uncertainty

**status:** dismissed_as_unverified

**source:** HM arXivv2 p1 sentence attributing decompositions for both F_3^a and F_a^3 to Dent

**claim:** The scope of the claimed full decomposition in both directions may be overstated; familiar Dent–Siemons result proves the Foulkes comparison for parameter3.

**evidence:** Only literature-scope concern, no verified counterexample or direct audit of the full Dent–Siemons paper performed.

**disposition:** Do not report as an established source error. Retain only this internal uncertainty.

**historical status:** Retained initial uncertainty. Later primary-source scope comparison appears below; this older reading limit is not the current evidence boundary.

## 6. Search-result identity mismatch

**status:** source_identity_mismatch_not_mathematical_defect

**source:** Search result on hexagonmath.org/pdf/2610.00724v1

**claim:** Search engine labels this q-Foulkes problemIII.

**evidence:** The primary arXiv abstract 2610.00724 is instead Reason in Style: Discovering and Controlling Style in Language Models.

**disposition:** Do not cite this search hit as a mathematical primary source or infer any theorem from it.

## 7. HM: weighted trace wording

**status:** confirmed_proof_prose_error

**source:** HM arXivv2 p6, proof of Thm1, paragraph after equation(8)

**exact passage:** we need to find the number of permutations τ and standard tableau t

**claim:** The prose treats the character value as the number of basis terms occurring in their own images, although equation(8) correctly records general coefficients.

**counterexample:** b=2,ν=(1,1),g1=g2=(1,2) after identifying the two factors. The two basis vectors both map to their negatives, so two basis vectors occur in their own images, but χ(g1,g2)=−2. Equivalently |C_S2(g1)|χ^ν(g1)=2·(−1).

**correction:** For each τ satisfying g2τg3^{-1}=τ, sum the diagonal coefficients d_t from equation(8); their sum is χ^ν(g1). Multiply by the number |C_Sb(g1)| of such τ.

**affectedScope:** Only counting wording in the character proof; displayed character formula and theorem remain valid via this immediate weighted-trace repair.

## 8. Dörfler–Ikenmeyer–Panova: repeated third weight, record 1

Source context: the Dörfler–Ikenmeyer–Panova public 2019/2020 preprints identified in the three-row article bibliography and original independent source reports. The record itself retains its exact inspected locators.

**status:** confirmed_in_two_public_preprints

**exact passage:** In the first case we have b_i α^i_3=2 – either b_i=2

**display locator:** 2020 p10 Prop4.5 first term [n choose1]_q [n+d−2 choose n]_q; same erroneous term in repeated-monomial paragraph near bottom of p10.

**visual evidence:** /tmp/lts-next-problem-20261130/gct-prop45-verify.png

**mathematical issue:** When a degree-n monomial has third exponent1 and multiplicity2, its middle exponent r contributes q^{2r}, not q^r. Thus the repeated-monomial term must be [n]_{q²}P_(d−2,n). The distinct pair term q[n choose2]_q is correct; their sum is [n+1 choose2]_q P_(d−2,n).

**counterexamples:**

```json
[
  {
    "a": 4,
    "b": 4,
    "lambda": [
      11,
      3,
      2
    ],
    "six_weight_counts": [
      14,
      10,
      9,
      5,
      4,
      3
    ],
    "true_multiplicity": 1,
    "printed_DIK": 3,
    "correct_product": 1
  },
  {
    "a": 4,
    "b": 4,
    "lambda": [
      10,
      4,
      2
    ],
    "six_weight_counts": [
      22,
      13,
      14,
      5,
      7,
      5
    ],
    "true_multiplicity": 2,
    "printed_DIK": 1,
    "correct_product": 2
  },
  {
    "a": 2,
    "b": 4,
    "lambda": [
      3,
      3,
      2
    ],
    "six_weight_counts": [
      6,
      4,
      6,
      3,
      3,
      2
    ],
    "true_multiplicity": 0,
    "printed_DIK": 1,
    "correct_product": 0
  }
]
```

**counterexample hand check:** For n=d=4, weight(11,3,2): one z² monomial contributes6; two z¹ monomials contribute8 (unordered middle exponents (0,0),(0,1),(0,2),(0,3),(1,1),(1,2) contribute2,2,1,1,1,1). Total14. Printed expression contributes17. The six Jacobi–Trudi weight counts14,10,9,5,4,3 give1, while the printed individual Specht formula gives3. All hypotheses hold: λ=(11,3,2)⊢16 and inner/outer4>3.

**independent small counterexample:** n=2,d=4,λ=(3,3,2): printed individual formula gives1; true coefficient is0 by Thrall even-row decomposition of h4[h2]. Direct independent weight counts6,4,6,3,3,2 also give0.

**script:** /tmp/foulkes-thirdrow-check.py

**affected scope:** Prop4.5 third-weight2 and Prop4.8 individual coefficient are false as printed (2019 Prop4.6 is the latter). The defect alone does not refute the swapped comparison or Cor4.10: their errors cancel.

**symmetric error cancellation:** Printed−correct individual generating expression E_ab=(1−q)([a]_q−[a]_{q²})Gaussian(a+b−2,a)=q(1−q)(q;q)_(a+b−2)/((1−q²)(q;q)_(a−2)(q;q)_(b−2)), symmetric in a,b. Hence Prop4.9 and its comparison corollary survive this repair at the identity level.

**correction:** Use M0=P_(b,a),M1=[a]_q P_(b−1,a),M2=[a−1]_q P_(b−1,a)+Gaussian(a+1,2)P_(b−2,a); then apply the same six-term determinant.

**secondary note repair:** The earlier local factored expression omitted a factor(1−q). Corrected here; the symmetric-error conclusion is unchanged. Native planner independently identified this secondary transcription error.

## 9. Dörfler–Ikenmeyer–Panova: repeated third weight, record 2

Source context: the Dörfler–Ikenmeyer–Panova public 2019/2020 preprints identified in the three-row article bibliography and original independent source reports. The record itself retains its exact inspected locators.

**status:** confirmed_in_two_public_preprints

**exact passage:** In the first case we have b_i α^i_3=2 – either b_i=2

**display locator:** 2020 p10 Prop4.5 first term [n choose1]_q [n+d−2 choose n]_q; same erroneous term in repeated-monomial paragraph near bottom of p10.

**visual evidence:** /tmp/lts-next-problem-20261130/gct-prop45-verify.png

**mathematical issue:** When a degree-n monomial has third exponent1 and multiplicity2, its middle exponent r contributes q^{2r}, not q^r. Thus the repeated-monomial term must be [n]_{q²}P_(d−2,n). The distinct pair term q[n choose2]_q is correct; their sum is [n+1 choose2]_q P_(d−2,n).

**counterexamples:**

```json
[
  {
    "a": 4,
    "b": 4,
    "lambda": [
      11,
      3,
      2
    ],
    "six_weight_counts": [
      14,
      10,
      9,
      5,
      4,
      3
    ],
    "true_multiplicity": 1,
    "printed_DIK": 3,
    "correct_product": 1
  },
  {
    "a": 4,
    "b": 4,
    "lambda": [
      10,
      4,
      2
    ],
    "six_weight_counts": [
      22,
      13,
      14,
      5,
      7,
      5
    ],
    "true_multiplicity": 2,
    "printed_DIK": 1,
    "correct_product": 2
  },
  {
    "a": 2,
    "b": 4,
    "lambda": [
      3,
      3,
      2
    ],
    "six_weight_counts": [
      6,
      4,
      6,
      3,
      3,
      2
    ],
    "true_multiplicity": 0,
    "printed_DIK": 1,
    "correct_product": 0
  }
]
```

**counterexample hand check:** For n=d=4, weight(11,3,2): one z² monomial contributes6; two z¹ monomials contribute8 (unordered middle exponents (0,0),(0,1),(0,2),(0,3),(1,1),(1,2) contribute2,2,1,1,1,1). Total14. Printed expression contributes17. The six Jacobi–Trudi weight counts14,10,9,5,4,3 give1, while the printed individual Specht formula gives3. All hypotheses hold: λ=(11,3,2)⊢16 and inner/outer4>3.

**independent small counterexample:** n=2,d=4,λ=(3,3,2): printed individual formula gives1; true coefficient is0 by Thrall even-row decomposition of h4[h2]. Direct independent weight counts6,4,6,3,3,2 also give0.

**script:** /tmp/foulkes-thirdrow-check.py

**affected scope:** Prop4.5 third-weight2 and Prop4.8 individual coefficient are false as printed (2019 Prop4.6 is the latter). The defect alone does not refute the swapped comparison or Cor4.10: their errors cancel.

**symmetric error cancellation:** Printed−correct individual generating expression E_ab=(1−q)([a]_q−[a]_{q²})Gaussian(a+b−2,a)=q(1−q)(q;q)_(a+b−2)/((1−q²)(q;q)_(a−2)(q;q)_(b−2)), symmetric in a,b. Hence Prop4.9 and its comparison corollary survive this repair at the identity level.

**correction:** Use M0=P_(b,a),M1=[a]_q P_(b−1,a),M2=[a−1]_q P_(b−1,a)+Gaussian(a+1,2)P_(b−2,a); then apply the same six-term determinant.

**secondary note repair:** The earlier local factored expression omitted a factor(1−q). Corrected here; the symmetric-error conclusion is unchanged. Native planner independently identified this secondary transcription error.

## 10. Hai–Zhu: degree-compatible order

**status:** confirmed

**source:** HaiZhu, Plethysm and orbit harmonics,arXiv2602.12623v1,p3Remark2.1

**exact passage:** the equality holds if g_1,...,g_m form a Gröbner basis of I

**local pdf:** /tmp/lts-next-problem-20261130/orbit-harmonics.pdf

**visual evidence:** /tmp/lts-next-problem-20261130/orbit-harmonics-remark21.png

**claim:** States grI=<τ(g_i)> for a Gröbner basis without restricting the monomial order to be degree-compatible; §2.1 defines arbitrary monomial orders.

**counterexample:** C[x,y],lex x>y. g1=x−y²,g2=y⁴−y is a Gröbner basis because its leading monomialsx,y⁴ are coprime. Top-degree parts generate(y²). But h=x²−y=(x+y²)g1+g2∈I,so τ(h)=x²∈grI and x²∉(y²).

**correction:** Require a degree-compatible Gröbner basis/order (or a suitable standard basis for the degree filtration).

**scope:** Local background remark. No claim that the inspected main orbit-harmonic character theorems are invalid.

## 11. HM: Dent attribution, primary-source scope

**status:** confirmed_attribution_scope_overstatement

**source:** Hegedus–Madireddi arXiv2110.01055v2,p1Dent attribution sentence; compare Dent–Siemons2000p236,§4Thm4.1 and§5Thms5.2–5.3

**claim:** HM attributes full Specht decompositions for both orientations with parameter3 to Dent.

**evidence:** Dent introduction explicitly identifies CP(3,k)decomposition as Thrall and gives its newproof in§4. The target CP(k,3)has lower bounds in§5 used for embedding, not a full-decomposition theorem.

**disposition:** Use exact primary Dent scope; do not treat arbitrary-outer inner3 decomposition as solved on this citation. This is a bibliographic scope finding, not a counterexample to a coefficient identity.

## 12. de Boeck–Paget–Wildon: generator bound

**status:** confirmed_minor_explanatory_bound_typo

**source:** deBoeck–Paget–Wildon inspected34pagepreprint,§2.5p17paragraph beforeLemma2.13

**claim:** After defining X(c)for c∈{2,...,d}, says the strictly upper-triangular Lie algebra is generated by X(2),...,X(c),where d is required for full algebra.

**counterexample:** d=3,c=2: X(2)=E12 alone cannot generate E23.

**correction:** Replace final boundc by d.

**scope:** AdjacentLemma2.13 correctly quantifies everyc∈{2,...,d}; no impact on using that lemma.

## 13. Reiner–Stanton: false fixed-degree converse

**source:** Reiner-Stanton preprint Proposition2 PDFp3

**url:** https://www-users.cse.umn.edu/~stant001/PAPERS/vicunim.pdf

**local pdf:** /tmp/lts-next-problem-20261130/reiner-stanton-differences.pdf

**visual:** /tmp/lts-next-problem-20261130/reiner-stanton-prop2.png

**exact passage:** Fix w in wedge^2(V), fix k, 2k<=m+2 ... Then phi is an injection from wedge^(k-2)V to wedge^kV if, and only if, w corresponds to a non-degenerate (skew-symmetric) bilinear form.

**counterexample:** m=4,k=2,w=e1 wedge e2. Map wedge^0 V=C -> wedge^2 V sends1 to nonzero w, so injective; w has rank2 and is degenerate. The nondegenerate=>injective implication used for the theorem remains valid. Do not repeat the false converse for a fixed k.

**journal limit:** Also checked actual journal version: both defects persist on journal p93. VOR PDF from TCD EMIS mirror, local /tmp/lts-next-problem-20261130/reiner-stanton-journal-1.pdf.

## 14. Reiner–Stanton: character shift

**source:** Reiner-Stanton preprint PDFp3 last line of displayed sl2 character calculation

**defect:** Eq(2.1) gives rawdifference=q^k B(q), hence B(q^2)=q^(-2k) rawdifference(q^2). Their final display drops this q^(-2k) factor relative to the preceding line. Correct final prefactor is q^(k(k-m-2)), not q^(k(k-m)).

**counterexample:** m=4,k=2: quotient character is q^-4+q^-2+1+q^2+q^4. Printed last expression has exponents0,2,4,6,8. This scalar/centering typo does not refute SU theorem, since they repeatedly work up to rescaling.

**journal limit:** Also checked actual journal version: both defects persist on journal p93. VOR PDF from TCD EMIS mirror, local /tmp/lts-next-problem-20261130/reiner-stanton-journal-1.pdf.

## 15. Stucky: example sign

**source:** Stucky arXiv1812.04578v3 PDFp3 example alpha=(3,4)

**local pdf:** /tmp/lts-next-problem-20261130/stucky-parity.pdf

**exact passage:** Both displayed numerical evaluations use 1/2(C(alpha;1)+C(alpha;-1)); first equals4, second equals1.

**counterexample:** C=1+q^2+q^3+q^4+q^6 gives C(1)=5,C(-1)=3, so plus expression is4 in both occurrences. Second sign must be minus to obtain1. The preceding Theorem1.3 correctly has minus for asymmetric bracelets.

## 16. Afentoulidis–Almpanis: real-form adjoints

**source:** Afentoulidis-Almpanis arXiv2209.12033v1 PDFp6

**exact passage:** there is a Hermitian form ... operator gamma(X) is self-adjoint for every X in q

**issue:** Literal complex-linear reading needs a real-form qualification: gamma(iX)=i gamma(X), so nonzero gamma(X) and gamma(iX) cannot both be self-adjoint. Compact-real-form adjoints are the intended framework; do not repeat literal all-complex-X wording. This does not refute the theorems using the correct adjoint convention.

## 17. Afentoulidis–Almpanis: kernel premise

**source:** Same Theorem3.8 proof PDFp13

**exact passage:** suppose (V tensor S)_mu intersects ker D_cubic nontrivially, i.e. there is index i with eigenvalue D^t equal0

**issue:** Displayed kernel assumption should be ker D^t to begin the claimed inclusion; the following argument and conclusion use that intended premise. This is a proof wording typo, not a counterexample to Theorem3.8.

## 18. Kimoto–Lee: sign-case labels, original record

**status:** confirmed typographical result-label error in inspected preprint only

**source:** Kimoto–Lee arXiv:1905.01414v1

**locator:** Corollary 5.8(ii), PDF p.16; corresponding last sentence following the Main Theorem on p.3

**claim:** Corollary 5.8(ii) correctly defines B_sgn but then prints the symmetric invariant space and Sym^3(Sym^m C^n) on its left-hand sides, rather than the sign component and Lambda^3(Sym^m C^n). The p.3 consequence sentence repeats B_inv in its second cardinality.

**evidence:** Visually verified Corollary 5.8(ii) against PDF p.16. For m=1,n>=3,D=(1,1,1), gamma_1=det(x_ij) belongs to B_sgn(1,D), so its cardinality is 1; but Sym^3(C^n) is irreducible of highest weight (3) and has no (1,1,1) constituent. Thus the printed symmetric-space equality is false. Lambda^3(C^n) has the intended constituent once.

**correction:** Replace symmetric-invariant space by the sign component and Sym^3 by Lambda^3 in Cor.5.8(ii); replace second B_inv cardinality by B_sgn in the p.3 sentence.

**affected:** Printed sign-case consequence labels only; the actual Main Theorem's two bases and the matrix model used in this route are distinct and consistent.

**disposition:** Do not use the mislabeled sign-case corollary as a supplier. No claim about the publisher version or a general failure of the paper is made.

## 19. Huang–Pandžić: orthogonal-complement inclusion

**source:** Huang-Pandzic monograph2006 Section9.4 first paragraph, printed169

**local pdf:** /tmp/lts-next-problem-20261130/huang-pandzic.pdf

**exact passage:** r1 subset r, and hence s superset s1, where s=r-perp and s1=r1-perp.

**counterexample:** In sl3 take r=sl2 plus its central Cartan direction (dimension4) and r1=Cartan (dimension2). Then dim s=4, dim s1=6, so s cannot contain s1. Orthogonal complements reverse inclusion: s subset s1. Their subsequent decomposition g=r1 plus s plus(r intersect s1) uses the correct direction, so this is an explanatory inclusion typo.

## 20. Paget–Wildon: irreducibility adjective

**status:** confirmed adjective/statement typo in inspected preprint, unrelated to the main constructive gap

**source:** Paget–Wildon, Minimal and maximal constituents of twisted Foulkes characters, local minimal.pdf

**locator:** §3.2, PDF p.7, printed p.6: 'By definition P(S^nu) affords the irreducible character phi_nu^(m^n)'.

**evidence:** Rendered and visually verified the exact sentence. At m=n=2 and nu=(2), P(S^nu) is the permutation module on the three unordered pair partitions of four letters. Its fixed all-ones line is a proper nonzero submodule of this three-dimensional module, so the module and its character are not irreducible. The example satisfies the section's m,n in N and nu partitioning n.

**correction:** Remove 'irreducible'; P(S^nu) affords the corresponding twisted/generalized Foulkes character, which is generally reducible.

**affected:** This background sentence only. The paper's decomposition problem and minimal/maximal constituent theorems already concern a generally reducible module; no defect in those main results follows.

**disposition:** Do not use the irreducibility adjective as a supplier. Attribute only to the inspected preprint, not an unread publisher version.

## 21. Friedman–Hanlon: boundary exception

**status:** confirmedlocalstatementomissionintheauditpreprint; mainstatementalreadyhasexception

**source:** Friedman-Hanlon, On the Betti Numbers of Chessboard Complexes, authorpreprintdatedMay14,1997, Theorem4.1 PDFp10.

**claim:** b_(r-1)=0 iff(m-r)(n-r)>r, withoutexcludingm=n=r.

**counterexample:** m=n=r=2: Delta_(2,2) istwodisjointedges, soH1=0, while(2-2)(2-2)>2 isfalse.

**correction:** Include m=n=r asavanishingexception, orrestrictawayfromthatcase. ThemainTheorem1.2states theconditionn>r or m>r, andTheorem4.4explicitlyhandlestheexception.

**affected scope:** OnlythelocalTheorem4.1omission; noobjectiontotheclassicaltop-homologydecompositionusedabove.

## 22. Isaac–Werry–Gould: characteristic-root indices

**source:** Isaac–Werry–Gould arXiv1412.6852v1

**locator:** Section2.3 PDFp2,lastsentence; Section2.4 PDFp3 correspondingdualformula

**passage:** α_j=λ_j+n−r; correspondingdualαbar_j=r−1−λ_j

**status:** confirmedindexingtypo, visuallycheckedp2

**evidence:** r isunbound in thedefinitions indexedbyj; correctindexedrootsareλ_j+n−j andj−1−λ_j, independentlyderivedfromthetensorCasimir andexplicitlygivenMolevEq2.32.

**affected claim:** Rootnotationonly; p7formulaapplieswithcorrectindexedroots.

## 23. Isaac–Werry–Gould: vanishing shift components

**source:** Isaac–Werry–Gould arXiv1412.6852v1

**locator:** Section3.1 PDFp5 assertionshiftcomponentsarelinearlyindependent; usedagainSection3.3 PDFp6

**status:** confirmedliteralboundaryqualificationneeded; finalprojectionformula notdisproved

**counterexample:** Take theone-dimensionaltrivialGL2 irrep andLeviGL1. ψ1=E12=0, andthereisonlyoneshiftcomponentψ[1]1=0. Theassertedlinearindependencefailsundergivenfinite-dimensionalirrephypotheses.

**effect:** Cannotcancelallshiftcomponentswithoutgeneric/nonzerochannelqualificationonboundarybranches. Independentmultiplicityspacecofactorproofabovehandlesallabsentchannels andverifiesthefinalformula.

**disposition:** Retainformulaasestablishedviaindependentproof; recordthisasproofstepqualificationratherthanfalsefinaltheorem.

## 24. Kimoto–Lee: discriminant factor

**id:** KL-gamma-index-discriminant

**status:** confirmed in inspected arXiv v1

**locator:** PDF p.12 displayed Phi(Delta); PDF p.13 Lemma5.4 sign-covariant formula and equation5.2

**printed claim:** Phi(Delta)=27alpha1 gamma1; (R2)^sgn=alpha1 gamma1 C[alpha2,alpha3]; 27alpha1^2 gamma1^2=4alpha2^3-alpha3^2.

**error:** With the source's definitions gamma1 is the full three-row determinant, while beta2,beta3 and their discriminant use only the first two rows. The correct factor is gamma2=delta12 delta13 delta23.

**verified counterexample:** Take the actual three-by-three matrix with rows(1,1,1),(0,1,2),(0,0,0). Then alpha1=1,beta2=1,beta3=2,alpha2=3,alpha3=0,gamma1=0,gamma2=2. Thus the printed equation5.2 says0=108, while replacing gamma1 by gamma2 gives27*4=108. Also T=(3,0,-3), so Phi(Delta)=54 whereas27alpha1 gamma1=0.

**correction:** Replace gamma1 by gamma2 in those three displayed claims. The Main Theorem proof on p.15 already uses the correct gamma2 identity and the correct sign factor appears in the subsequent invariant calculation.

**disposition:** Confirmed mislabeling affecting auxiliary printed statements; the corrected identity is independently verified by direct expansion. This does not refute the Main Theorem, whose spanning/leading-term proof uses the corrected factor. Publisher version not inspected; do not attribute beyond this exact preprint.

**boundedReport:** docs/research/ten-minute-literature-pass/foulkes-ten-minute-invariant-literature.json

## 25. Kimoto–Lee: sign-case labels, timed-pass record

**id:** KL-sign-corollary-labels

**status:** confirmed in inspected arXiv v1, retained from earlier independent review

**locator:** PDF p.16 Corollary5.8(ii); corresponding consequence sentence on p.3

**printed claim:** The sign-basis cardinality is paired with the symmetric-invariant space and Sym^3(Sym^m V), rather than the sign component and Lambda^3(Sym^m V); p.3 repeats B_inv for the second cardinality.

**verified counterexample:** For m=1,n>=3 and highest weight(1,1,1), gamma1=det belongs to B_sgn and gives cardinality one. Sym^3 V has highest weight(3) only and has no determinant constituent. Lambda^3 V has the intended determinant once.

**correction:** Use the sign-isotypic space and Lambda^3 in Corollary5.8(ii), and B_sgn for the second p.3 cardinality.

**disposition:** Copied consequence labels only. Do not use the incorrectly labeled displayed corollary as a supplier; the actual distinct Main Theorem bases remain the source's intended result. Publisher version not inspected.

**boundedReport:** docs/research/ten-minute-literature-pass/foulkes-ten-minute-invariant-literature.json

## 26. Kimoto–Lee: dismissed generator-name concern

**id:** KL-beta2-beta3-name-swap

**status:** dismissed as a substantive defect; retained notation concern

**locator:** Proposition5.1 displayed generator list compared with introduction and its proof

**observation:** One list interchanges the names beta2 and beta3. Both polynomial generators remain present; alpha2,alpha3 and the algebra they generate are symmetric under this exchange. This harmless label exchange does not obstruct the generation or leading-monomial argument.

**boundedReport:** docs/research/ten-minute-literature-pass/foulkes-ten-minute-invariant-literature.json

## 27. Bowman–Paget–Wildon: two-row output index

**source:** BPWarXiv2311.02721v2

**locator:** PDFp52Cor11.3(i)prooffirstdisplay;visual /tmp/bpw-ramified-p52.png

**status:** confirmedindexingtypo

**printed claim:** Targetplethysmpartitionis(mn−b,b),whiletherighthandsidecountsT_rminusT_(r−1).

**counterexample:** b0,r6,n6,m6satisfiesn≥r+b. Printedleftsidep((6),(6),(36,0))=1 (trivialconstituent). Printedrightsideispartition6minuspartition5=11−7=4; allpartitionsfit6×6.

**correction:** Replaceoutput(mn−b,b)by(mn−r,r). MainCor11.3statementalreadyhasr.

**boundedReport:** docs/research/ten-minute-literature-pass/foulkes-ten-minute-positive-literature.json

## 28. Bowman–Paget–Wildon: cap bound

**source:** BPWarXiv2311.02721v2

**locator:** PDFp52Cor11.3(ii)proof,cap-equalityphrase

**status:** confirmedtypo

**printed claim:** MP_b^(r−b)(r)=MP_b(r) inthesentenceaboutauniquemissingpair.

**counterexample:** r5,b1:unrestrictedMP1(5)contains((5),empty); capm4excludesit. ThusMP1^4(5)≠MP1(5).

**correction:** UnrestrictedsetequalsMP_b^(r−b+1)(r),notthesmaller-capset.

**boundedReport:** docs/research/ten-minute-literature-pass/foulkes-ten-minute-positive-literature.json

## 29. Bowman–Paget–Wildon: marked-pair order

**source:** BPWarXiv2311.02721v2

**locator:** PDFp52Cor11.3(iii)proof,displayeduniquemissingpair

**status:** confirmedcoordinate-order typo

**printed claim:** Missingpairis((r),empty)forb0.

**counterexample:** Bydefinitionthefirstmarkedpartitionhaslengthb0,so((r),empty)haswrongfirstlength1. Forr5itdoesnotbelongtoMP0(5).

**correction:** Thepairis(empty,(r)), whichhasemptyfirstpartitionandnosingletonsecondpartition.

**boundedReport:** docs/research/ten-minute-literature-pass/foulkes-ten-minute-positive-literature.json

## 30. Bowman–Paget–Wildon: plethysm degree

**source:** BPWarXiv2311.02721v2

**locator:** PDFp52Cor11.4proofirstplethysm

**status:** confirmeddegree/index typo

**printed claim:** Innerpartition(r−b)butoutputfirstpartm(r+b)−r withfree m.

**counterexample:** r5,b1andm5:outerpartition(5,1)size6,inner(4)size4,givingdegree24;printedoutput(25,5)hasdegree30. Thetermdoesnotformavalidplethysmcoefficient.

**correction:** Replace m(r+b)by(r−b)(r+b),asinthecorrectCor11.3(ii)statement.

**boundedReport:** docs/research/ten-minute-literature-pass/foulkes-ten-minute-positive-literature.json

## 31. Gillespie–Rhoades: conjectural basis counterexample

**source:** Gillespie-Rhoades arXiv:2005.02110v3, all-shape semistandard higher-Specht basis conjecture; restated as Conjecture2.11 in CGH2609.12255v1

**status:** confirmed counterexample to a conjecture, not a false proved theorem

**locator:** CGH Section2.5, PDFp8, visually checked

**counterexample:** mu=(2,2,2,2,2). In French rows from bottom to top, S has rows[1,1,2,4],[2,3,4,5],[3],[5]. Its cocharge rows are[0,0,0,2],[1,1,1,3],[2],[2]. This is a valid semistandard filling of the stated content. The top two singleton rows lie in the same first column and both carry exponent2. Their transposition fixes the monomial and commutes with row symmetrization, while column antisymmetrization changes sign. Thus every proposed F_T^S is zero.

**disposition:** Do not import that conjecture as an all-shape basis supplier. The proved two-row and later three-row/hook theorems are unaffected.

**boundedReport:** docs/research/ten-minute-literature-pass/foulkes-ten-minute-specht-literature.json

## 32. Liu: transposition indices

**source:** Liu arXiv:0812.0435v1

**status:** confirmed local index typo, not failure of the main result

**locator:** Proposition4.3 proof, PDFp10, visually checked

**claim:** The transposition tau is described as switching(i2,j1) and(i2,j2) in C_D, immediately after(i2,j1) was declared absent from D. These would also be in one row rather than a column.

**correction:** The intended tau switches(i1,j2) and(i2,j2), the two present boxes in column j2. Conjugation by sigma then gives the two boxes that occupy row i2 after the row move. This repairs the displayed sign-cancellation argument.

**disposition:** Retain the theorem with this local proof correction; no broader source defect is asserted.

**boundedReport:** docs/research/ten-minute-literature-pass/foulkes-ten-minute-specht-literature.json

## Ledger reporting note

Version-bound source defects and reading limits remain distinct from generated research errors. A Casimir row-shift error in an intermediate computation was corrected by direct Q3 inversion; it does not affect the proved GL3 theorem. Apparent singleton-coefficient disagreement was resolved as an orbit/diagram basis change. No full Foulkes solution or novelty certification is claimed.
