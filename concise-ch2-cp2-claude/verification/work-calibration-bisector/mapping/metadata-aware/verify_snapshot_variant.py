"""Read-only snapshot policy probe, not a full main audit or mapping execution."""
from pathlib import Path
import ast
import json
from copy import deepcopy
from metadata_snapshot import check_original_snapshot, check_metadata_adjustment, sha
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
D=Path(__file__).resolve().parent
snapshot=json.loads((R/'provenance/source-snapshot.json').read_text())
# Run only the actual checker comparison/classifier definitions, with its hash
# function supplied directly; no main checker work or main file writes occur.
module=ast.parse((R/'scripts/check_concise.py').read_text())
functions=[n for n in module.body if isinstance(n,ast.FunctionDef) and n.name in {'compare_snapshot','classify_original_snapshot'}]
assert len(functions)==2
namespace={'Path':Path,'digest':sha}
exec(compile(ast.Module(body=functions,type_ignores=[]),'<actual-checker-snapshot-functions>','exec'),namespace)
raw=namespace['compare_snapshot'](Path(snapshot['source']),snapshot['files'])
classification=namespace['classify_original_snapshot'](snapshot['files'],raw)
copied={p:h for p,h in snapshot['files'].items() if p=='Drk.lean' or p.startswith('Drk/')}
report={'original_snapshot':raw,'original_snapshot_classification':classification,
 'copied_drk_snapshot':namespace['compare_snapshot'](R,copied),'audit_script_sha256':sha(R/'scripts/check_concise.py')}
measured=check_original_snapshot(report,R)
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
adjustment=R/'verification/work-calibration-bisector/metadata-audit-adjustment.json'
check_metadata_adjustment(report,R,{'path':str(adjustment.relative_to(R)),'sha256':sha(adjustment)},current)
rejections={}
for name in ['hidden_raw_drift','hidden_metadata_drift','false_nonmetadata_unchanged','wrong_metadata_inventory']:
 bad=deepcopy(report)
 if name=='hidden_raw_drift': bad['original_snapshot']['unchanged']=True
 elif name=='hidden_metadata_drift': bad['original_snapshot_classification']['metadata']['changed']=[]
 elif name=='false_nonmetadata_unchanged': bad['original_snapshot_classification']['non_metadata']['unchanged']=False
 else: bad['original_snapshot_classification']['metadata_paths']=[]
 try: check_original_snapshot(bad,R)
 except ValueError as error: rejections[name]=str(error)
 else: raise AssertionError('Expected rejection: '+name)
result={'status':'passed-snapshot-only-read-only-probe','full_main_audit_claimed':False,
 'checker_sha256':report['audit_script_sha256'],'helper_sha256':sha(D/'metadata_snapshot.py'),
 'observation':measured,'rejections':rejections,'original_files_written':False,'main_files_written':False}
(D/'snapshot-only-probe.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'raw_unchanged':raw['unchanged'],
 'nonmetadata_checked':classification['non_metadata']['files_checked'],'metadata_checked':classification['metadata']['files_checked'],
 'copied_checked':len(copied),'guard_rejections':len(rejections)},indent=2))
