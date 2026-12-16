from pathlib import Path
import json,hashlib,gzip
from datetime import datetime,timezone
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
rp=R/'verification/concise-audit.json';r=read(rp);rh=sha(rp)
assert r['status']=='passed'
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
assert r['source_sha256']==current and len(current)==91
assert sha(R/'scripts/check_concise.py')==r['audit_script_sha256']
assert all(sha(R/p)==h for p,h in r['audit_helpers_sha256'].items())
raw={x['name']:x for x in read(R/'verification/concise-dependencies-raw.json')}
counts={}
for label,p in {
 'encoder':R/'verification/integration-constructive-encoders-owned-axioms.json',
 'witness_helper':R/'verification/integration-witness-audit-fixed-helper-owned-axioms.json',
 'covariance':R/'verification/integration-projector-covariance-canonical-owned-axioms.json',
}.items():
    rows=read(p)
    assert len(rows)=={'encoder':19,'witness_helper':5,'covariance':74}[label]
    for x in rows:
        assert x['name'] in raw,x['name']
        actual=raw[x['name']]
        assert set(actual['axioms'])==set(x['axioms']),x['name']
        if x['kind']=='theorem':assert actual['kind']=='theorem'
    counts[label]=len(rows)
core=read(R/'verification/foundation-core-audit.json')
assert core['status']=='passed' and all(current[p]==h for p,h in core['source_sha256'].items())
cr=read(R/'verification/foundation-core-axioms.json')
assert len(cr)==549
assert {x['name'] for x in cr}=={n for n,x in raw.items() if x['module'] in core['module_counts']}
for x in cr:assert raw[x['name']]['kind']==x['kind'] and raw[x['name']]['axioms']==x['axioms']==[]
stages=read(R/'verification/staged-drafts.json')
assert len(stages)==53
assert sum('integrated_successor' in x for x in stages)==51
assert [x['path'] for x in stages if 'integrated_successor' not in x]==['staging/HamiltonianNormalization.lean','staging/DirectSoundnessDraft.lean']
for x in stages:
    assert sha(R/x['path'])==x['sha256']
    if 'integrated_successor' not in x:
        assert x['path'] in ['staging/HamiltonianNormalization.lean','staging/DirectSoundnessDraft.lean']
        continue
    s=x['integrated_successor']
    assert s['report_sha256']==rh and s['source_sha256']==current[s['path']]
    for q in x.get('additional_integrated_successors',[]):assert q['source_sha256']==current[q['path']]
linked=[]
for p in (R/'verification').glob('integration-*.json'):
    m=read(p)
    if isinstance(m,dict) and 'main_integration_audit' in m:
        a=m['main_integration_audit']
        assert a['report_sha256']==rh,p
        assert all(current[q]==h for q,h in a['source_sha256'].items()),p
        linked.append(p.name)
assert len(linked)==19
for a in read(R/'verification/integration-projector-covariance-snapshot-archives.json')['archives']:
    p=R/a['archive'];assert sha(p)==a['archive_sha256'];h=hashlib.sha256()
    with gzip.open(p,'rb') as f:
        for chunk in iter(lambda:f.read(1048576),b''):h.update(chunk)
    assert h.hexdigest()==a['original_sha256']
sa=read(R/'verification/source-ledger-audit.json')
assert sa['status']=='passed' and sa['concise_audit_sha256']==rh
assert sa['ledger_sha256']==sha(R/'provenance/compact-dual-source-ledger.json')
assert sa['audit_script_sha256']==sha(R/'scripts/check_source_ledger.py')
assert sa['whole_assertions_proved']==28 and sa['checked_component_records']==122
assert sa['named_environment_count']+sa['unnumbered_item_count']==695
assert len(r['witness_implementation_audit']['code_definitions'])==10
assert all(x['axioms']==[] for x in r['witness_implementation_audit']['code_definitions'].values())
re=read(R/'verification/integration-encoder-covariance-reconciliation.json')
assert re['report_sha256']==rh and re['source_sha256']==current
assert re['public_theorems']==r['theorem_count']
assert r['original_snapshot']['unchanged'] and r['copied_drk_snapshot']['unchanged']
out={'status':'passed','time_utc':datetime.now(timezone.utc).isoformat(),
 'report_sha256':rh,'main_integration_manifests':len(linked),'fresh_source_files':91,
 'staged_total':53,'integrated_stages':51,'pending_stages':2,
 'matched_foundation_declarations':549,'matched_private_declarations':counts,
 'witness_codes_empty':len(r['witness_implementation_audit']['code_definitions']),
 'source_records':695,'whole_assertions':28,'source_components':122,
 'compressed_snapshots_lossless':True,'original_unchanged':True,'copied_Drk_unchanged':True}
(R/'verification/integration-encoder-covariance-final-freshness.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
