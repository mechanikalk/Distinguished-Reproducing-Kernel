from pathlib import Path
from datetime import datetime, timezone
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');V=R/'verification';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
rp=V/'concise-audit.json';r=read(rp);assert r['status']=='passed'
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]};assert len(current)==96 and current==r['source_sha256']
assert sha(R/'scripts/check_concise.py')==r['audit_script_sha256'] and all(sha(R/p)==h for p,h in r['audit_helpers_sha256'].items())
assert r['original_snapshot']['unchanged'] and r['copied_drk_snapshot']['unchanged']
# Check both source trees again, rather than relying only on earlier audit flags.
snap=read(R/'provenance/source-snapshot.json');orig=Path(snap['source'])
assert all((orig/p).is_file() and not (orig/p).is_symlink() and sha(orig/p)==h for p,h in snap['files'].items())
copied={p:h for p,h in snap['files'].items() if p=='Drk.lean' or p.startswith('Drk/')};assert all(not (R/p).is_symlink() and sha(R/p)==h for p,h in copied.items())
deps=read(V/'concise-dependencies.json');assert all(sha(R/p)==h for p,h in deps['reachable_source_sha256'].items())
foundation=read(V/'foundation-core-audit.json');assert foundation['status']=='passed' and all(sha(R/p)==h for p,h in foundation['source_sha256'].items());assert foundation['declaration_count']==549 and foundation['theorem_count']==186 and not foundation['axiom_union']
stages=read(V/'staged-drafts.json');assert len(stages)==57
for e in stages:
 assert sha(R/e['path'])==e['sha256'];a=e['integrated_successor'];assert a['report_sha256']==sha(rp) and a['source_sha256']==current[a['path']]
 for x in e.get('additional_integrated_successors',[]):assert x['source_sha256']==current[x['path']]
linked=[]
for p in V.glob('integration-*.json'):
 d=read(p)
 if isinstance(d,dict) and 'main_integration_audit' in d:
  a=d['main_integration_audit'];assert a['report_sha256']==sha(rp)
  assert a['source_sha256'] and all(current[q]==h for q,h in a['source_sha256'].items());linked.append(str(p.relative_to(R)))
assert len(linked)==24
l=read(V/'source-ledger-audit.json');assert l['status']=='passed' and l['ledger_sha256']==sha(R/'provenance/compact-dual-source-ledger.json') and l['concise_audit_sha256']==sha(rp) and l['audit_script_sha256']==sha(R/'scripts/check_source_ledger.py');assert (l['whole_assertions_proved'],l['checked_component_records'],l['checked_correction_records'])==(29,124,2)
rec=read(V/'integration-soundness-moment-reconciliation.json');assert rec['report_sha256']==sha(rp) and rec['source_sha256']==current and rec['goal_status']=='active'
# All preserved immutable evidence must still match its relocation manifest.
preserved=0
for p in V.glob('*-preserved-artifacts.json'):
 d=read(p)
 if not isinstance(d,dict):continue
 for source,x in d.items():
  if isinstance(x,dict) and 'path' in x and 'sha256' in x:
   assert sha(R/x['path'])==x['sha256'],x['path'];preserved+=1
summary={'status':'passed','time_utc':datetime.now(timezone.utc).isoformat(),'main_report_sha256':sha(rp),'source_files':len(current),'original_snapshot_files':len(snap['files']),'copied_Drk_files':len(copied),'linked_manifests':linked,'staged_records':len(stages),'preserved_artifact_hashes_checked':preserved,'foundation_report_sha256':sha(V/'foundation-core-audit.json'),'source_ledger_report_sha256':sha(V/'source-ledger-audit.json'),'reconciliation_sha256':sha(V/'integration-soundness-moment-reconciliation.json'),'numeric_soundness_empty_owned':19,'full_inverse_no_choice_owned':58,'source_whole':29,'source_components':124,'separate_corrections':2,'goal_status':'active'}
(V/'integration-soundness-moment-final-freshness.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
