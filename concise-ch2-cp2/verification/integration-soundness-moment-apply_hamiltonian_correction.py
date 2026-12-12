from pathlib import Path
from datetime import datetime, timezone
import argparse, copy, hashlib, json

R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
rp=R/'verification/concise-audit.json'
r=read(rp)
assert r['status']=='passed'
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
assert r['source_sha256']==current
assert sha(R/'scripts/check_concise.py')==r['audit_script_sha256']
assert all(sha(R/p)==h for p,h in r['audit_helpers_sha256'].items())
assert r['original_snapshot']['unchanged'] and r['copied_drk_snapshot']['unchanged']
assert sha(R/'verification/integration-hamiltonian-normalization-source-issue-proposal.json')=='1cedde953e1806143685aa09eca1100a9c367296a4959ba2c82c0c2228887295'
assert sha(R/'verification/integration-hamiltonian-normalization-manifest.json')=='72352cd051b44039d41adfdc4aad8de195c84fdb7330dbedb0a197c7323d4829'
proposal=read(R/'verification/integration-hamiltonian-normalization-source-issue-proposal.json')
assert sha(R/'Concise/HamiltonianNormalization.lean')=='543866f3af4dc72059c481ba85b36a1b21c6714fa431483e917813acdc3a2dd7'
for span in proposal['source_spans_exact']:
    p=R/span['path']
    assert sha(p)==proposal['manuscript_sha256']
    exact='\n'.join(p.read_text().splitlines()[span['line_start']-1:span['line_end']])
    assert exact==span['source_tex']
    assert hashlib.sha256(exact.encode()).hexdigest()==span['source_sha256']
routes=read(R/'verification/integration-hamiltonian-normalization-route-config.json')
for root,required in routes.items():
    assert set(required)<=set(r['geometric_construction_audit']['routes'][root]['required_present'])
raw=read(R/'verification/concise-dependencies-raw.json')
owned=[x for x in raw if x['module']=='Concise.HamiltonianNormalization']
assert len(owned)==29 and sum(x['kind']=='theorem' for x in owned)==24
by={x['name']:x for x in raw}
lp=R/'provenance/compact-dual-source-ledger.json';ledger=read(lp)
before=copy.deepcopy(ledger)
def counts(l):
    return (len(l['environments'])+len(l['unnumbered_assertions']),sum(x['concise_status']=='proved-in-concise' for x in l['environments']),sum(c.get('status')=='proved-in-concise' for x in l['environments'] for c in x['covered_components']))
assert counts(before)==(695,28,122)
baseline=read(Path('/private/tmp/CH2SoundnessNormalizationBaseline/provenance/compact-dual-source-ledger.json'))
target='CDI:signed-moment-map-packets:proposition:hamiltonian-identity'
owner=next(x for x in ledger['environments'] if x['id']==target)
assert owner==next(x for x in baseline['environments'] if x['id']==target)
assert owner['concise_status']=='open-to-map' and not owner['covered_components']
issue=proposal['proposed_issue']
issues=ledger['unnumbered_inventory_scope']['CDI']['source_issues']
assert issue['id'] not in {x['id'] for x in issues}
assert issue['related_issue'] in {x['id'] for x in issues}
e=issue['corrected_source_evidence']
assert e['source_status_transfer'] is False
assert e['internal_solution_membership']=={'status':'not-certified','formula':None,'certificate':None}
e['status']='corrected-scalar-and-printed-intermediate-refutation-proved-in-concise'
e['verification_status']='full-build-and-axiom-audit-passed'
e['verification_report']='verification/concise-audit.json'
e['verification_report_sha256']=sha(rp)
e['verification_audit_started_utc']=r['time_utc']
e['axiom_dependencies']={}
for loc in e['declarations']:
    n,p=loc['declaration'],loc['path']
    assert by[n]['module']=='Concise.HamiltonianNormalization' and by[n]['kind']=='theorem'
    assert p=='Concise/HamiltonianNormalization.lean'
    assert n in r['axiom_reports']
    assert 'theorem '+n.rsplit('.',1)[1] in (R/p).read_text().splitlines()[loc['line']-1]
    e['axiom_dependencies'][n]=r['axiom_reports'][n]
e['verification_source_sha256']={e['path']:sha(R/e['path'])}
issue['source_span_evidence']=proposal['source_spans_exact']
issues.append(issue)
restored=copy.deepcopy(ledger)
assert restored['unnumbered_inventory_scope']['CDI']['source_issues'].pop()==issue
assert restored==before and counts(ledger)==counts(before)
assert owner==next(x for x in ledger['environments'] if x['id']==target)
parser=argparse.ArgumentParser();parser.add_argument('--apply',action='store_true');args=parser.parse_args()
if args.apply:lp.write_text(json.dumps(ledger,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'applied':args.apply,'issue':issue['id'],'source_status_transfer':False,
 'owning_assertion_status':owner['concise_status'],'owning_assertion_components':len(owner['covered_components']),
 'new_corrected_evidence':1,'assertion_count_change':0,'component_count_change':0,
 'main_report_sha256':sha(rp),'checked_utc':datetime.now(timezone.utc).isoformat()},indent=2))
