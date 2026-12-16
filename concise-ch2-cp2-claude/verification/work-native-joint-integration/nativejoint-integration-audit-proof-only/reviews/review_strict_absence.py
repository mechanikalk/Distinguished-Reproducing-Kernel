"""Append-only independent supplement for the two strict-absence postchecks."""
from pathlib import Path
import ast, hashlib, json
A=Path(__file__).resolve().parents[1]
H=A/'preparation-history/strict-absence-before-execution'
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
base_path=A/'reviews/foundation-status-plan-review.json'
assert sha(base_path)=='ef1523c6d95cbe3091707cbda650e8ba9325d3833a153a4888b07e57920f1ce0'
base=read(base_path)
assert sha(H/'reviews/foundation-status-plan-review.json')==sha(base_path)
for path,expected in base['reviewed_files'].items():
 p=Path(path)
 if p in (A/'common.py',A/'preparation-checks.json'):
  assert sha(H/p.name)==expected
 else:
  assert sha(p)==expected,p
expected=(H/'common.py').read_text().replace(
 "  p=Path(row['path']);assert p.is_file()==row['exists'],p\n",
 "  p=Path(row['path']);assert p.is_file()==row['exists'],p\n  if not row['exists']:assert not p.exists() and not p.is_symlink(),p\n").replace(
 " for p in conditions['absent_sidecars']:assert not Path(p).exists(),p",
 " for p in conditions['absent_sidecars']:assert not Path(p).exists() and not Path(p).is_symlink(),p")
assert (A/'common.py').read_text()==expected
ast.parse(expected)
preparation=read(A/'preparation-checks.json')
for path,h in preparation['files'].items():assert sha(path)==h,path
checks=read(H/'targeted-checks.json')
reviewed=dict(base['reviewed_files'])
for p in (A/'common.py',A/'preparation-checks.json',base_path,H/'common.py',H/'preparation-checks.json',H/'reason.json',H/'targeted-checks.json',Path(__file__)):
 reviewed[str(p)]=sha(p)
report={
 'status':'independent-audit-plan-review-passed','reviewer':'foundation_status','unresolved':[],
 'reviewed_files':reviewed,
 'supersedes_execution_approval':{'path':str(base_path),'sha256':sha(base_path),'reason':'Only the two absent-path postchecks are strengthened; all current execution inputs are rebound here.'},
 'checked_change':'An absent sidecar or receipt/trace path must have neither an existing filesystem entry nor a dangling symlink. Present-file hashes and physical-path policy, receipts, collectors, graph/axiom/provenance checks, and mathematical sources are unchanged.',
 'targeted_check_evidence':checks,
 'inherited_scope':base['contract'],
 'inherited_findings':base['findings'],
 'scope_limits':base['scope_limits'],
 'Lean_Lake_probe_or_collector_executed_by_review':False,
 'source_or_artifact_changes':False,
}
out=A/'reviews/foundation-status-strict-absence-review.json'
assert not out.exists()
out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'path':str(out),'sha256':sha(out),'common_sha256':sha(A/'common.py')}))
