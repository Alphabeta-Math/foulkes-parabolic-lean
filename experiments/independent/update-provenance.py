from pathlib import Path
import hashlib,json,platform
root=Path('/tmp/foulkes-parabolic-scratch')
files=['check.py','check-results.json','check-results-rerun.json','make-detailed.py','check-detailed.py','check-results-detailed.json','REPRODUCE.txt']
artifacts=[dict(path=str(root/name),sha256=hashlib.sha256((root/name).read_bytes()).hexdigest(),bytes=(root/name).stat().st_size) for name in files]
details=json.loads((root/'check-results-detailed.json').read_text())
assert len(details['comparisons'])==427
assert all(c['passed'] for c in details['comparisons'])
assert (root/'check-results.json').read_bytes()==(root/'check-results-rerun.json').read_bytes()
provenance={'python_version':platform.python_version(),'dependencies':'Python standard library only','artifacts':artifacts,'original_rerun_byte_identical':True,'detailed_comparisons':len(details['comparisons']),'all_detailed_comparisons_passed':True,'generation_note':'The initial detailed-log generator matched a local variable named out and produced an IndentationError. It was corrected to match only the top-level out declaration. The original script/output were unchanged; the corrected detailed script ran successfully.'}
(root/'test-artifact-provenance.json').write_text(json.dumps(provenance,indent=2)+'\n')
p=Path('/tmp/foulkes-parabolic-route.json')
r=json.loads(p.read_text())
r['reproducible_test_artifacts']={'manifest_path':str(root/'test-artifact-provenance.json'),**provenance}
r['theorem_1_specialization']={
 'exact_parameters':'Set V=the trivial S_a module, W=S^nu, k=b and select m_1=b, with every other m_j=0. Then R=trivial S_(a-1), T=S_(a-1) wr S_b, and F_eta^R is precisely the original F_eta^(a-1).',
 'intermediate_form':'The full-k formula itself gives U=Ind_graph(pi)^(S_b x S_((a-1)b)) Inf(S^nu), with trivial tensor-base fiber. Applying the separately stated standard diagonal-induction identity gives the displayed Theorem 1 formula.',
 'coefficient_match':'Our g(mu,eta,nu)=dim Hom(S^nu,S^mu tensor S^eta) is exactly the article c^nu_(mu,lambda) after renaming eta=lambda. Self-duality means no partition conjugation appears.',
 'a_2_boundary':'When a=2, S_(a-1) wr S_b=S_b and the inner module is trivial, hence F_eta^R=S^eta. This gives the article equation (3).',
 'assessment':'The full-k formula plus diagonal induction specializes exactly to the existing Theorem 1. The formula alone identifies its induced graph summand; the diagonal lemma is the extra standard step that exposes the Kronecker decomposition.'
}
r['standard_vs_new_conclusions']={
 'standard_mathematics':'The full-k statement is ordinary finite-group Mackey restriction with the wreath/Young intersection explicitly identified. The transversal coefficient formula is Mackey plus the standard diagonal-induction decomposition and tensor-Hom adjunction. The reducible-inner expansion uses standard branching, LR restriction, and induction in stages.',
 'published_status_limit':'No claim is made that the exact arbitrary-V displayed identity was previously published, or that it is globally new. The original source presents the trivial-inner specialization as Theorem 1 and asks Question 15 for more general inner Specht modules. The supplied formula is a proved structural extension of that specialization, requiring a literature comparison before any novelty statement.',
 'multiplicity_limit':'No new numerical Specht multiplicity is obtained here. Coefficients g are Kronecker coefficients; the second factors retain generalized Foulkes/plethysm coefficients. The main full positive multiplicity problem is unchanged.',
 'question_15_scope':'This provides a formal Mackey analogue of equation (1) and an explicit transversal summand in the requested style. It does not establish a full Specht decomposition of that summand or of F(V,W).'
}
p.write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({'manifest':str(root/'test-artifact-provenance.json'),'report':str(p),'report_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'original_script_sha256':artifacts[0]['sha256'],'original_output_sha256':artifacts[1]['sha256'],'detailed_output_sha256':artifacts[5]['sha256']},indent=2))
