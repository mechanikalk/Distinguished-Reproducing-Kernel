from pathlib import Path
from datetime import datetime, timezone
import argparse, hashlib, json

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
rp = R/'verification/concise-audit.json'
r = read(rp)
f = read(R/'verification/foundation-core-audit.json')
old = read(Path('/private/tmp/CH2EncoderCovarianceBaseline/verification/concise-audit.json'))
assert old['theorem_count'] == 2272
assert r['status'] == f['status'] == 'passed'
current = {str(p.relative_to(R)): sha(p) for p in [R/'Concise.lean', *sorted((R/'Concise').rglob('*.lean'))]}
assert len(current) == 91 and r['source_sha256'] == current
assert sha(R/'scripts/check_concise.py') == r['audit_script_sha256']
assert all(sha(R/p) == h for p,h in r['audit_helpers_sha256'].items())
assert len(r['certificate_route_audit']) == 122
assert len(r['geometric_construction_audit']['routes']) == 152
checks = r['checker_replacement_audit']
assert len(checks['executables']) == 27 and len(checks['equivalences']) == 26
assert all(x['axioms'] == [] for x in checks['executables'].values())
member = r['membership_implementation_audit']
assert len(member['definitions']) == 3 and len(member['equivalences']) == 5
witness = r['witness_implementation_audit']
assert len(witness['code_definitions']) == 10 and len(witness['equivalences']) == 10
assert len(witness['witness_consumers']) == 7
assert all(x['axioms'] == [] for x in witness['code_definitions'].values())
assert f['declaration_count'] == 549 and f['theorem_count'] == 186
assert len(f['module_counts']) == 11 and not f['axiom_union']
assert all(current[p] == h for p,h in f['source_sha256'].items())
assert r['original_snapshot']['unchanged'] and r['copied_drk_snapshot']['unchanged']
raw = read(R/'verification/concise-dependencies-raw.json')
main = {x['name']:x for x in raw if x['module'] in f['module_counts']}
core = {x['name']:x for x in read(R/'verification/foundation-core-axioms.json')}
assert main.keys() == core.keys() and len(main) == 549
assert all(main[n]['kind'] == core[n]['kind'] and main[n]['axioms'] == core[n]['axioms'] == [] for n in main)
encoder = [x for x in raw if x['module'] == 'Concise.ConstructiveTraceEncoder']
assert len(encoder) == 19 and sum(x['kind']=='theorem' for x in encoder) == 11
assert sum(x['axioms']==[] for x in encoder) == 17
covariance = [x for x in raw if x['module'] == 'Concise.ProjectorCovariance']
assert len(covariance) in (73,74)
assert all(set(x['axioms']) <= {'Classical.choice','Quot.sound','propext'} for x in covariance)
ledger = read(R/'provenance/compact-dual-source-ledger.json')
whole = [x for x in ledger['environments'] if x['concise_status'] == 'proved-in-concise']
components = sum(c.get('status') == 'proved-in-concise' for x in ledger['environments'] for c in x['covered_components'])
assert len(whole) == 28 and components == 122
cov = next(x for x in ledger['environments'] if x['id'] == 'CDI:signed-moment-map-packets:proposition:projector-and-coadjoint-covariance')
assert cov['concise_status'] == 'proved-in-concise'
assert cov['correspondence']['internal_solution_membership']['status'] == 'not-certified'
sa = read(R/'verification/source-ledger-audit.json')
assert sa['status'] == 'passed' and sa['ledger_sha256'] == sha(R/'provenance/compact-dual-source-ledger.json')
assert sa['concise_audit_sha256'] == sha(rp) and sa['whole_assertions_proved'] == 28 and sa['checked_component_records'] == 122
assert sa['audit_script_sha256'] == sha(R/'scripts/check_source_ledger.py')

changes = {}
stages = read(R/'verification/staged-drafts.json')
mapping = {'TraceEncoder':'ConstructiveTraceEncoder', 'ProjectorCovarianceDraft':'ProjectorCovariance'}
assert {Path(e['path']).stem for e in stages if 'integrated_successor' not in e} == set(mapping) | {'HamiltonianNormalization','DirectSoundnessDraft'}
for e in stages:
    assert sha(R/e['path']) == e['sha256']
    stem = Path(e['path']).stem
    prev = e.get('integrated_successor')
    if stem in mapping:
        successor = 'Concise/'+mapping[stem]+'.lean'
        e.setdefault('historical_check_status',e['status'])
        e.setdefault('historical_scope',e['scope'])
        e['status'] = 'historical-checked-draft-with-integrated-successor'
        e['scope'] = 'Historical separately checked draft with a fully audited canonical successor. Original bytes, direct-check scope and evidence remain preserved; this draft is not separately imported or counted twice.'
    elif prev:
        assert prev
        successor = prev['path']
    else:
        assert stem in {'HamiltonianNormalization','DirectSoundnessDraft'}
        continue
    e['integrated_successor'] = {'path':successor, 'source_sha256':current[successor],
        'verification_status':'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
        'report':'verification/concise-audit.json', 'report_sha256':sha(rp)}
    for q in e.get('additional_integrated_successors',[]): q['source_sha256'] = current[q['path']]
assert len(stages) == 53 and sum('integrated_successor' in e for e in stages) == 51
assert [e['path'] for e in stages if 'integrated_successor' not in e] == ['staging/HamiltonianNormalization.lean','staging/DirectSoundnessDraft.lean']
changes[R/'verification/staged-drafts.json'] = json.dumps(stages,indent=2)+'\n'
new = {
    'integration-constructive-encoders.json':['ConstructiveTraceEncoder'],
    'integration-witness.json':['ConstructiveWitness','SolutionMembership','CubicCertificate','CubicCheckerBridge','ProductSolution','CompatibleCertificate'],
    'integration-projector-covariance.json':['ProjectorCovariance'],
}
assert all((R/'verification'/n).is_file() for n in new)
linked = 0
for p in sorted((R/'verification').glob('integration-*.json')):
    m = read(p)
    if not isinstance(m,dict): continue
    if p.name in new:
        m.setdefault('historical_direct_check_status',m['status'])
        m['status'] = 'full-main-integration-build-signature-and-exhaustive-module-owned-axiom-audit-passed'
        paths = ['Concise/'+n+'.lean' for n in new[p.name]]
    elif 'main_integration_audit' in m:
        paths = list(m['main_integration_audit'].get('source_sha256',{}))
    else: continue
    m['main_integration_audit'] = {'status':'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
        'report':'verification/concise-audit.json','report_sha256':sha(rp),
        'source_sha256':{q:current[q] for q in paths}}
    if 'main_integration_status' in m: m['main_integration_status'] = 'Full combined main audit passed; see main_integration_audit.'
    changes[p] = json.dumps(m,indent=2)+'\n'
    linked += 1
assert linked == 19

def edit(path,replacements,append=''):
    p = R/path
    t = p.read_text()
    for before,after in replacements:
        assert before in t,(path,before)
        t = t.replace(before,after)
    changes[p] = t+append

owned, deps = r['owned_declaration_audit'], r['dependency_summary']
nums = [('2,272',f"{r['theorem_count']:,}"),('3,474',f"{owned['declaration_count']:,}"),
        ('2,420',f"{owned['theorem_count']:,}"),('5,828',f"{r['import_report']['module_count']:,}"),
        ('3,885',f"{deps['reachable_local_theorems']:,}"),('189 local modules',f"{deps['reachable_local_modules']} local modules")]
edit('README.md',nums+[
    ('122 certificate-route and 137 construction-route','122 certificate-route and 152 construction-route'),
    ('25 empty-axiom executable checker routes and 24','27 empty-axiom executable checker routes and 26'),
    ('has three definition-route checks and five unconditional equivalence checks.',
     'has three definition-route checks and five unconditional equivalence checks.\nTen actual witness-code generators also have empty axiom sets, with ten\nexact-bridge and seven witness-consumer routes checked separately.'),
    ('Twenty-seven of the 198','Twenty-eight of the 198'),('twenty-five CDI assertions','twenty-six CDI assertions'),
    ('27 whole mappings and 119 component records','28 whole mappings and 122 component records'),
    ('The 49 historical drafts','The 51 historical drafts'),
    ('One checked Trace/list encoder staging record remains outside the main audit;\ncanonical witness callers have not yet been changed. Its exact status and scope\nare recorded in `verification/staged-drafts.json`; no source-coverage promotion\nfollows merely from a separate draft check.',
     'All 51 historical staging records now have integrated successors. The complete\nTrace/list structural encoders supply actual certificate-code generators and the\nsupported-membership existence witness. Exact-code theorems preserve the previous\nsyntax and code values for every input; soundness and semantic bridges retain\nthe documented foundational dependencies.'),
],append='''\n`ProjectorCovariance` proves the three-clause projector, centered-projector and\ncoadjoint covariance proposition on arbitrary finite-dimensional Hermitian carriers, with actual\nprojective descent, representative independence, signed-matrix and admitted-event\napplications. Nonnull guards remain explicit. This maps CDI3410–3423; it does\nnot supply an internal certificate for the whole geometric assertion or resolve\nthe separate Hamiltonian normalization issue.\n''')
edit('docs/foundations-audit.md',[
    ('5,828',f"{r['import_report']['module_count']:,}"),
    ('is not claimed to have an empty axiom set. Integrating the Trace/list witness\nencoders, reducing axioms in existing semantic soundness proofs, and reducing\nthe external scalar foundations remain further obligations.',
     'is not claimed to have an empty axiom set. The integrated structural Trace/list\nencoders now supply actual certificate witnesses. Reducing axioms in existing\nsemantic soundness proofs and reducing the external scalar foundations remain\nfurther obligations.'),
],append='''\n`ConstructiveTraceEncoder` covers every Trace proof tree and every child list,\nincluding inference-invalid trees and arbitrary child lists. Both executable encoders have\nempty axiom sets. Of 19 owned declarations, 17 have empty sets; the two universal\nold-code equality bridges retain the standard three axioms. Together with the\nchecker layers, the audit now enforces 27 empty-axiom executable roots and 26\nuniversal equivalence routes.\n\nActual witness computation has a separate audit: ten certificate-code definitions\nhave empty axiom sets and exclude the legacy Trace/list encoders and listed\nchecking/semantic shortcuts. Ten exact-bridge routes and seven consumer routes\npreserve the old formulas, code values and full membership conditions. All 114\nexisting source-declared public types are unchanged. A finite-index numeral\npreviously introduced `propext` through its `NeZero` instance; explicit bounded\nconstructors remove it, with definitional equalities proving the complete old\nformula and proof-tree syntax. The full soundness/completeness proofs, lower\nsyntax, Nat and kernel foundations remain. Evidence is in\n`verification/integration-constructive-encoders.json` and\n`verification/integration-witness.json`.\n''')
edit('docs/concise-obligations.md',[
    ('twenty-seven full checked assertion mappings','twenty-eight full checked assertion mappings'),
    ('25 empty-axiom executable roots and 24 universal equivalence routes.',
     '27 empty-axiom executable roots and 26 universal equivalence routes. Ten actual witness-code generators have empty axiom sets, with exact-code preservation and seven consumer routes checked.'),
    ('Interpretation of the full internal logical calculus and remaining native arithmetic is open.',
     'Projector, centered-projector and coadjoint covariance now hold on the actual projective quotient and admitted event. Interpretation of the full internal logical calculus and remaining native arithmetic is open.'),
])
edit('docs/compact-dual-source-ledger.md',[
    ('Twenty-five exact CDI assertions','Twenty-six exact CDI assertions'),
    ('remaining 169 CDI assertions','remaining 168 CDI assertions'),
    ('Verification update: twenty-five CDI assertions','Verification update: twenty-six CDI assertions'),
    ('giving twenty-seven proved named assertions.','giving twenty-eight proved named assertions.'),
    ('all 27 whole mappings, 119 component records','all 28 whole mappings, 122 component records'),
],append='''\nCDI3410–3423 now has a complete checked three-clause covariance correspondence.\nThe projector and centered projector transform by conjugation; the real moment\npairing transforms by inverse conjugation. The construction descends to actual\nprojective rays, is independent of representatives and scalar lifts, and has\nsigned-matrix and admitted-event applications. Nonnull guards and the arbitrary finite-dimensional\nHermitian carrier are retained. Whole internal certification and the separate\nHamiltonian proposition remain open.\n''')
edit('docs/next-algebraic-mappings.md',[
    ('includes Trace/list witness encoders, axiom reduction of the existing semantic soundness\nproofs, and scalar/module reduction;',
     'at that checkpoint included Trace/list witness encoders. The current remaining work\nincludes axiom reduction of existing semantic soundness proofs and scalar/module reduction;'),
    ('is a reviewed proof-chain discrepancy, not a Lean refutation or a promoted\nsource theorem.', 'is now a separately checked scalar correction and counterexample in\n`staging/HamiltonianNormalization.lean`; it is not a refutation of the whole\nHamiltonian proposition or a promoted source theorem.'),
    ('Hamiltonian proposition or a promoted source theorem. The three-clause projector/centered/coadjoint covariance\nproposition at CDI3410–3423 is the next independent algebraic target.',
     'Hamiltonian proposition or a promoted source theorem. The independent three-clause projector/centered/coadjoint\ncovariance proposition at CDI3410–3423 is now integrated and fully mapped.'),
    ('equalities for every tree/list. It remains the sole pending staging record.\nCurrent canonical witness callers have not yet been rewritten.',
     'equalities for every tree/list. Its canonical successor and actual witness\ncallers now pass the combined audit, with ten empty-axiom code generators.\nAll 51 historical staging records have integrated successors. These implementation\nchanges do not encode the entire geometric source language internally.'),
])
for doc in ['README.md','docs/next-algebraic-mappings.md']:
    changes[R/doc] += '\nThe checked scalar draft, `staging/HamiltonianNormalization.lean`, remains\noutside the main audit. It proves the signed-normalization scalar correction\nand refutes only the missing-sign equality at CDI3403–3405; the whole\nHamiltonian proposition remains open. It is recorded separately in\n`verification/staged-hamiltonian-normalization.json`, with no source-coverage\npromotion.\n'
for doc in ['README.md','docs/foundations-audit.md','docs/next-algebraic-mappings.md']:
    changes[R/doc] += '\nThe pending draft `staging/DirectSoundnessDraft.lean` proves numeric\nsoundness directly for the complete existing proof syntax and every raw-code\npair. Its twelve owned theorem constants exclude `Classical.choice` and the\nlegacy checker/soundness shortcuts; `propext` and `Quot.sound` remain. Raw\nacceptance yields truth of the actual decoded formula for every Nat valuation.\nDesignated-formula encoding round trips, canonical witness/member consumers\nand geometric semantics have not been replaced by this draft. Its strict\ncompile, complete owned audit, routes and independent review are preserved in\n`verification/staged-direct-soundness.json`. There are 53 staging records in\ntotal: 51 integrated historical drafts and these two separately checked drafts.\n'
summary = {'status':'passed','time_utc':datetime.now(timezone.utc).isoformat(),
    'report_sha256':sha(rp),'source_sha256':current,'source_files':len(current),
    'public_theorems':r['theorem_count'],'owned_declarations':owned['declaration_count'],
    'owned_theorems':owned['theorem_count'],'foundation_modules':11,
    'foundation_declarations':549,'foundation_theorems':186,'certificate_routes':122,
    'construction_routes':152,'checker_executables':27,'checker_equivalences':26,
    'membership_definitions':3,'membership_equivalences':5,'witness_codes':10,
    'witness_equivalences':10,'witness_consumers':7,'ledger_whole':28,'ledger_components':122,
    'staged_total':53,'staged_integrated':51,'pending_staged':2,'main_linked_manifests':linked,
    'covariance_main_owned':len(covariance),'original_snapshot_unchanged':True,
    'copied_Drk_unchanged':True,'goal_status':'active',
    'scope':'Exact witness implementation replacement and full external projector/coadjoint covariance; scalar foundations, full-datum uniqueness and whole geometric internal certification remain open.'}
changes[R/'verification/integration-encoder-covariance-reconciliation.json'] = json.dumps(summary,indent=2)+'\n'
parser = argparse.ArgumentParser()
parser.add_argument('--apply',action='store_true')
args = parser.parse_args()
for p,t in changes.items():
    if args.apply: p.write_text(t)
print(json.dumps({'applied':args.apply,'files':len(changes),'summary':summary},indent=2))
