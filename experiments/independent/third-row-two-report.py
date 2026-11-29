from pathlib import Path
import json,hashlib
root=Path('/tmp/foulkes-parabolic-scratch'); report=Path('/tmp/foulkes-parabolic-route.json')
r=json.loads(report.read_text())
r['third_row_two_cancellation']={
 'status':'Complete English derivation of the Gaussian product and a positive marked-KOH-tree-pair count for this family. Independently computed here. Worldwide novelty unassessed; KOH and marking machinery are published results. This does not solve the full uniform Foulkes decomposition problem.',
 'parameters':'a,b>3, N=ab, 2<=r<=floor((N-2)/2), lambda=(N-r-2,r,2). All Gaussian binomials and q-integers use their usual polynomial conventions.',
 'verified_weight_series':{'P':'P_(b,a)=Gaussian(a+b,b).','M1':'[a]_q*P_(b-1,a).','M2':'[a-1]_q*P_(b-1,a)+Gaussian(a+1,2)*P_(b-2,a).','argument':'In Sym^b(Sym^a C^3), use ordinary monomial multisets. A z-weight-1 multiset has exactly one chosen degree-a monomial with z exponent1, whose y exponent ranges0..a-1; remaining monomials have z exponent0. For z-weight2 either choose one z^2 monomial (y exponent0..a-2), or choose a size2 multiset from the a z^1 monomials. The latter generating series is Gaussian(a+1,2), including repeated choices with y exponent2j. These give exactly M1 and M2.'},
 'jacobi_trudi':{'six_terms':'m_lambda=[q^r]M2-[q^(r+1)]M1-[q^(r-1)]M2+[q^(r+1)]P+[q^(r-1)]M1-[q^r]P.','G':'Thus m_lambda=[q^r](1-q)G, with G=M2-(1+q^-1)M1+q^-1 P=q^-1(P-[a+1]_q*P_(b-1,a))+Gaussian(a+1,2)*P_(b-2,a). The Laurent negative term cancels.','factorization':'G=q^2*Gaussian(b-1,2)*Gaussian(a+b-2,b). Hence m_lambda=[q^(r-2)](1-q)*Gaussian(b-1,2)*Gaussian(a+b-2,b).'},
 'factorization_proof':[
 'Divide G by P_(b-2,a). Gaussian ratios give P_(b-1,a)/P_(b-2,a)=(1-q^(a+b-1))/(1-q^(b-1)) and P_(b,a)/P_(b-1,a)=(1-q^(a+b))/(1-q^b).',
 'Subtract [a+1]_q: (1-q^(a+b))/(1-q^b)-(1-q^(a+1))/(1-q) = -q(1-q^(b-1))(1-q^a)/((1-q)(1-q^b)).',
 'Consequently G/P_(b-2,a)=(1-q^a)/(1-q)*[(1-q^(a+1))/(1-q^2)-(1-q^(a+b-1))/(1-q^b)].',
 'The numerator of the bracket is q^2-q^b-q^(a+1)+q^(a+b-1)=q^2(1-q^(b-2))(1-q^(a-1)). Therefore G=q^2 P_(b-2,a)*(1-q^a)(1-q^(a-1))(1-q^(b-2))/((1-q)(1-q^2)(1-q^b)).',
 'Cancel Gaussian factorials: the last expression is q^2*Gaussian(a+b-2,b)*Gaussian(b-1,2). This is an identity of rational functions and, because the final expression is a polynomial, proves the polynomial identity.'
 ],
 'positive_objects':{
  'name':'Pairs of KOH trees with joint fusion marks',
  'tree_definition':'Use exactly PPS Definition3.2: a KOH tree of type(n,k) is rooted and has ordered children. A vertex is labelled(mu,n,k), mu partition k. For k=1 it is a leaf with mu=(1), recorded by label n>=0. For k>=2, for each distinct row length j of mu, in increasing j order, it has one child of type(n_j,m_j(mu)), where n_j=(n+2)j-2*sum_i min(j,mu_i). Only nonnegative n_j are allowed. Continue until leaves. The partition choice at every internal node is part of the object, even if two trees have identical leaf data.',
  'pair_and_shift':'Choose a first KOH tree of type(b-3,2) and a second KOH tree of type(a-2,b). Concatenate their DFS left-to-right leaf labels d1,...,dL. Set D=ab-6 and delta=(D-sum d_i)/2. KOH ensures delta is a nonnegative integer.',
  'marks':'Give the concatenated leaves integer marks k1,...,kL such that 0=k1<=...<=kL=r-2-delta and, for every i<L, 0<=k_(i+1)-k_i<=min(sum_(j<=i)d_j-2*k_i,d_(i+1)). A negative endpoint means there are no objects.',
  'conclusion':'The number of these tree pairs with marks is exactly the multiplicity of S^(ab-r-2,r,2) in F_b^a. Object admissibility uses only integer partitions, tree labels, and the displayed inequalities; it does not compute a plethysm coefficient, rank, or signed sum.'
 },
 'positive_count_proof':[
 'PPS Proposition3.4, obtained by iterating its Theorem3.1 KOH identity, gives Gaussian(n+k,k)=sum_T q^((nk-sum leaf labels)/2)*product_leaf[d+1]_q. Apply it independently at (n,k)=(b-3,2) and (a-2,b). The product Gaussian has degree D=2(b-3)+b(a-2)=ab-6. Every tree pair contributes q^delta*product_i[d_i+1]_q with 2delta+sum d_i=D.',
 'Put t=r-2. The partition range gives t<=D/2. In each tree-pair summand, if t<delta its coefficient difference is zero. Otherwise t-delta<=(sum d_i)/2. PPS Lemma4.2 then says [q^(t-delta)](1-q)*product_i[d_i+1]_q is precisely the number of marks obeying the displayed inequalities.',
 'Summing these nonnegative counts over tree pairs gives [q^t](1-q)*Gaussian(b-1,2)*Gaussian(a+b-2,b), which equals the Specht multiplicity by the verified Jacobi-Trudi and factorization calculation. No unimodality assertion alone is being substituted for the object count.'
 ],
 'proof_dependencies':['Frobenius characteristic/Schur-Weyl identification ch F_b^a=h_b[h_a]','ordinary monomial basis of Sym^b(Sym^a C^3)','Jacobi-Trudi determinant and Hall inner product','Gaussian partition generating function and elementary factorial ratios','PPS Theorem3.1/Definition3.2/Proposition3.4 KOH expansion','PPS Lemma4.2 product-q-integer successive-difference count'],
 'example':json.loads((root/'marked-tree-results.json').read_text())['example'],
 'computations':{'polynomial_and_weight_checks':json.loads((root/'third-row-two-results.json').read_text()),'marked_tree_checks':json.loads((root/'marked-tree-results.json').read_text())},
 'source_reading':[{'source':'Dorfler-Ikenmeyer-Panova, On geometric complexity theory: Multiplicity obstructions are stronger than occurrence obstructions, supplied NSF PDF dated18March2020','url':'https://par.nsf.gov/servlets/purl/10173796','coverage':'Read exact Proposition4.5 and its repeated-monomial case on printed p10, Proposition4.8 and proof p12, Proposition4.9 and Corollary4.10 pp12-13. Inspected original PDF p10 and p12 visually. No audit of the full paper or other versions.'},{'source':'Pak-Panova-Swanson, arXiv:2511.02312v3, supplied two-row.pdf/txt','coverage':'Read Theorem3.1, Definition3.2, Proposition3.4, Lemmas4.1-4.2 and their proofs, Definition4.4/Theorem4.5; printed pp5-10 in this PDF. The positive object formula uses exactly these published tree and product-marking constructions.'}],
 'novelty_limit':'The factorization is a local elementary calculation. The positive family follows by applying the published PPS machinery to its Gaussian product. The supplied DIK individual-coefficient formula is defective as documented below, but a source error does not establish worldwide novelty of the corrected identity or its positive interpretation. No exhaustive prior-art search was conducted for the exact product formula.',
 'full_problem_limit':'Only output partitions with third row exactly2 and no further rows are treated. Arbitrary output partitions retain the full open positive-combinatorial-rule gap.',
 'unproved_conjectures':'None needed for the stated English argument. Novelty, source-version status, and independent proof review remain unresolved editorial/status questions, not mathematical inputs.'
}
new_defect={
 'status':'confirmed against supplied original PDF and independent exact monomial enumeration',
 'source':'Dorfler-Ikenmeyer-Panova, supplied NSF PDF dated18March2020, Proposition4.5 and proof p10, Proposition4.8 and proof p12; URL https://par.nsf.gov/servlets/purl/10173796',
 'exact_claim':'In c_(L,k,2), Proposition4.5 uses Gaussian(n,1)_q*Gaussian(n+d-2,n)_q for the repeated z-weight-1 monomial case. Proposition4.8 consequently uses q(1-q^n)(1-q^2+q-q^n)/(1-q^2) multiplying Gaussian(n+d-2,n).',
 'reason':'If a chosen monomial has z exponent1 and y exponentj and is repeated twice, its y exponent is2j. The repeated-choice generating function is [n]_(q^2), not [n]_q. Together with the distinct-pair term q*Gaussian(n,2), this equals Gaussian(n+1,2).',
 'counterexample':'Take n=d=4 and lambda=(11,3,2), satisfying all stated shape conditions. Directly enumerate all multisets of4 degree4 monomials in x,y,z. The six Jacobi-Trudi weight multiplicities are14,10,9,5,4,3, giving14-10-9+5+4-3=1. Printed Proposition4.8 gives3. Its erroneous z-weight2 coefficients here are17 at (11,3,2) and10 at (12,2,2).',
 'correction':'Replace [n]_q in that first Proposition4.5 term by [n]_(q^2). In Proposition4.8 replace1-q^2+q-q^n by1-q^(n+1). The corrected result factors as [q^(k-2)](1-q)*Gaussian(d-1,2)*Gaussian(n+d-2,d).',
 'affected_scope':'The individual-weight formula and individual third-row2 plethysm formula in Propositions4.5/4.8. This does not refute Proposition4.9 or Corollary4.10: the printed-minus-correct individual error is [q^(k-1)](1-q)*Gaussian(d,2)*Gaussian(n+d-2,d), whose product is the symmetric q-multinomial [n+d-2]!_q/([2]!_q[n-2]!_q[d-2]!_q), so it cancels under swapping n,d.',
 'version_limit':'Finding applies to the supplied NSF PDF with recorded hash. No claim that all subsequent versions or publisher versions retain the error.',
 'reproduction':'python3 /tmp/foulkes-parabolic-scratch/third-row-two-check.py',
 'visual_evidence':[str(root/'gct-p10.png'),str(root/'gct-p12.png')]
}
r['source_defects']=[x for x in r['source_defects'] if 'Dorfler-Ikenmeyer-Panova' not in x.get('source','')]+[new_defect]
files=['third-row-two-check.py','third-row-two-results.json','marked-tree-check.py','marked-tree-results.json','gct-p10.png','gct-p12.png']
prov={'artifacts':[{'path':str(root/f),'sha256':hashlib.sha256((root/f).read_bytes()).hexdigest()} for f in files], 'source_artifacts':[{'path':p,'sha256':hashlib.sha256(Path(p).read_bytes()).hexdigest()} for p in ['/tmp/lts-next-problem-20261130/gct.pdf','/tmp/lts-next-problem-20261130/two-row.pdf']]}
(root/'third-row-two-provenance.json').write_text(json.dumps(prov,indent=2)+'\n')
r['third_row_two_cancellation']['reproducibility']=dict(manifest=str(root/'third-row-two-provenance.json'),commands=['python3 /tmp/foulkes-parabolic-scratch/third-row-two-check.py > /tmp/foulkes-parabolic-scratch/third-row-two-results.json','python3 /tmp/foulkes-parabolic-scratch/marked-tree-check.py > /tmp/foulkes-parabolic-scratch/marked-tree-results.json'],**prov)
report.write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({'report':str(report),'report_sha256':hashlib.sha256(report.read_bytes()).hexdigest(),'manifest':str(root/'third-row-two-provenance.json')},indent=2))
