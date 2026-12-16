from pathlib import Path
import hashlib,json,re
from collections import Counter
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-construction-validity';D=Q/'semantics';C=Q/'candidate/Concise'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
s=C/'ConstructionValiditySemantics.lean';o=s.with_suffix('.olean')
assert sha(s)=='116365064d307b4ad0c637e81061c6820a8ca72757fc7a28abcc001551e5a126'
assert sha(o)=='80fb693b38e3f3ea3bd211c9a3e138b31d2c74b3734b25269b171ce003119d4b'
assert sha(D/s.name)==sha(s) and sha(D/o.name)==sha(o)
a=read(D/'owned-routes-audit.json');assert a['status']=='passed' and a['owned_count']==len(a['rows'])==50 and len(a['routes'])==24
assert read(D/'audit-result.json')['returncode']==read(D/'compile-3-result.json')['returncode']==0
frozen=read(Q/'frozen/manifest.json');assert all(sha(Q/'frozen'/p)==h['sha256'] for p,h in frozen['files'].items())
main=read(R/'verification/concise-audit.json');current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]};assert current==main['source_sha256'] and len(current)==111
named={'Concise.ConstructionValiditySemantics.'+n for n in re.findall(r'^theorem (\w+)',s.read_text(),re.M)}
record={'status':'strict-compile-owned-axioms-and-all-owned-forbidden-routes-passed-unpromoted',
 'candidate_source':{'path':str(s.relative_to(R)),'sha256':sha(s)},'candidate_artifact':{'path':str(o.relative_to(R)),'sha256':sha(o)},
 'core_source_sha256':sha(C/'ConstructionValidityCore.lean'),'core_artifact_sha256':sha(C/'ConstructionValidityCore.olean'),
 'frozen_dependency_manifest_sha256':sha(Q/'frozen/manifest.json'),'main_report_sha256':sha(R/'verification/concise-audit.json'),
 'current_main111_sources_unchanged':True,'owned_declarations':50,'owned_kinds':dict(Counter(r['kind'] for r in a['rows'])),
 'source_named_theorems':24,'axiom_histogram':dict(Counter('|'.join(sorted(r['axioms'])) for r in a['rows'])),
 'all_builtin_memo_equal':a['all_builtin_memo_equal'],'all_owned_forbid_old_recipe_validity':True,
 'forbidden':['Concise.ProjectiveArithmetic.'+n+'_valid' for n in ['add','neg','sub','mul']],
 'public_routes_checked':24,'generated_owners':[r['name'] for r in a['rows'] if r['name'] not in named],
 'scope':'Generic every-node signed coefficient truth implies full existing recursive Valid, four exactAST formula/accepted/certified endpoints, and arbitrary finite Number representatives via existing general transport. Complex/calibrated frame and scalar/module foundations remain. Separate3-module candidate remains unpromoted; simpler zero-absorption successor is being investigated elsewhere.',
 'source_freeze_note':'No further edits to this source/artifact. Early compile1 failed solely because private dependency package shadowed missing imports; final strictcompile3 passed.',
 'files':{str(p.relative_to(D)):sha(p) for p in sorted(D.rglob('*')) if p.is_file()}}
assert not(D/'manifest.json').exists();(D/'manifest.json').write_text(json.dumps(record,indent=2)+'\n');print('Manifest',sha(D/'manifest.json'));print('Files',len(record['files']))
