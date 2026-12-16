"""Freeze the canonical calibration candidate only after all checks pass."""
from pathlib import Path
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import shutil

D = Path(__file__).resolve().parent
R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
P = R / 'verification/next-projective-frame-calibration-checkpoint'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
old = 'Concise.ProjectiveFrameCalibrationDraft'
new = 'Concise.ProjectiveFrameCalibration'
source = D / 'Concise/ProjectiveFrameCalibration.lean'
assert sha(P/'manifest.json') == 'fbd2a15f1dc97b10c0aa576d0ed888d39ae43c78c2cd6d0e41280079fa114ce6'
assert sha(R/'verification/concise-audit.json') == '5af9a20e0cea92adfb916825d4ade969dbae3144ab30e2d12fba01a35fbdbdee'
assert sha(source) == '56dd314ba0445e0b5b098fc4e1be7a36ee9009e169cac4d532b10eee20cfa950'
assert source.read_text() == (P/'Concise/ProjectiveFrameCalibrationDraft.lean').read_text().replace(old,new)
for stem in ['Concise-ProjectiveFrameCalibration','Preservation','Audit','Signatures']:
    result = read(D/(stem+'-result.json'))
    assert result['status'] == 'passed' and result['returncode'] == 0, stem
preservation = read(D/'preservation-lean.json')
assert preservation['status'] == 'passed'
assert preservation['original_owned'] == preservation['canonical_owned'] == 29
assert len(preservation['rows']) == 29
assert all(all(row[k] for k in ['type','body','universes','kind']) for row in preservation['rows'])
owned = read(D/'owned-axioms.json')
assert len(owned) == len({r['name'] for r in owned}) == 29
assert sum(r['kind']=='theorem' for r in owned) == 22
actual = {r['name']:{'kind':r['kind'],'axioms':sorted(r['axioms'])} for r in owned}
expected = {n.replace(old,new):v for n,v in read(P/'owned-contract.json')[old].items()}
assert actual == expected
contract = {new:actual}
(D/'owned-contract.json').write_text(json.dumps(contract,indent=2)+'\n')
routes = read(D/'routes.json')
configs = read(D/'route-config.json')
assert len(routes) == len(configs) == 9
assert len({r['root'] for r in routes}) == 9
by = {r['root']:r for r in routes}
for config in configs:
    row = by[config['root']]
    assert row['passed'] is True
    assert {r['target'] for r in row['required']} == set(config['required'])
    assert row['forbidden_absent'] == config['forbidden']
    assert row['forbidden_prefixes_absent'] == config['forbidden_prefixes']
    for path in row['required']:
        assert path['path'][0] == row['root'] and path['path'][-1] == path['target']
assert read(D/'main-route-config.json') == configs
signatures = read(D/'source-signatures.json')
assert signatures['count'] == 24 and len(signatures['rows']) == 24
signature_source = (D/'Signatures.lean').read_text()
assert sum(line.startswith('#check ') for line in signature_source.splitlines()) == 24
assert sum(line.startswith('#print axioms ') for line in signature_source.splitlines()) == 24
dependencies = read(D/'dependency-inputs.json')
assert len(dependencies) == 105
for original,h in dependencies.items():
    p = Path(original)
    target = D/'Concise'/p.relative_to(R/'.lake/build/lib/lean/Concise')
    assert sha(target) == h
shutil.copyfile(P/'independent-source-review.json',D/'predecessor-source-review.json')
hist = dict(Counter(','.join(sorted(r['axioms'])) or '[]' for r in owned))
assert hist == {'Classical.choice,Quot.sound,propext':27,'[]':1,'propext':1}
files = [
    'Concise/ProjectiveFrameCalibration.lean','Concise/ProjectiveFrameCalibration.olean',
    'Concise/ProjectiveFrameCalibrationDraft.lean','Concise/ProjectiveFrameCalibrationDraft.olean',
    'inputs.json','dependency-inputs.json','LEAN_PATH','run.py','freeze_manifest.py',
    'scope.md','source-signatures.json','predecessor-source-review.json',
    'Audit.lean','Audit.log','Audit-result.json','owned-axioms.json','owned-contract.json',
    'routes.json','route-config.json','main-route-config.json',
    'Preservation.lean','Preservation.log','Preservation-result.json','preservation-lean.json',
    'Signatures.lean','Signatures.log','Signatures-result.json',
    'Concise-ProjectiveFrameCalibration.log','Concise-ProjectiveFrameCalibration-result.json',
]
manifest = {
    'status':'strict-canonical-preservation-owned-axiom-and-routes-passed',
    'time_utc':datetime.now(timezone.utc).isoformat(),
    'source':'Concise/ProjectiveFrameCalibration.lean','source_sha256':sha(source),
    'main_cohort_sources_before_integration':106,'canonical_integration':False,
    'predecessor_manifest':str(P/'manifest.json'),'predecessor_manifest_sha256':sha(P/'manifest.json'),
    'renaming':{old:new},'compiled_declarations_preserved':29,
    'preservation_normalization':preservation['normalization'],
    'source_named_signatures':24,'source_named_theorems':18,
    'owned_declarations':29,'owned_theorems':22,'axiom_histogram':hist,
    'all_owned_builtin_memo_agree':True,'required_forbidden_routes':9,
    'physical_private_prerequisites':105,
    'files':{name:sha(D/name) for name in files},
    'scope':read(P/'manifest.json')['scope'],
    'main_writes':False,
}
target = D/'manifest.json'
assert not target.exists()
target.write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'manifest':str(target),'sha256':sha(target),'files':len(files),'owned':29,'theorems':22,'routes':9},indent=2))
