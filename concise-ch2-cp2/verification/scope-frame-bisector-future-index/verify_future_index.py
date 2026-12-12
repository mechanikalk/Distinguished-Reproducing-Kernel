"""Read-only future package verifier. Output is private; no main writes/builds."""
from pathlib import Path
from collections import Counter
import argparse,hashlib,json,datetime
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();load=lambda p:json.loads(p.read_text())
def need(b,s):
 if not b:raise RuntimeError(s)
def main():
 parser=argparse.ArgumentParser();parser.add_argument('--inputs',type=Path,default=D/'future-index-inputs.json');parser.add_argument('--output',type=Path,default=D/'future-checkpoint-index.json');args=parser.parse_args()
 need(args.output.resolve().is_relative_to(Path('/private/tmp')),'Only private output allowed')
 pins=load(args.inputs);need(pins['ready'] is True,'Future package input cohort not frozen')
 report_path=R/'verification/concise-audit.json';report=load(report_path)
 need(sha(report_path)==pins['expected_main_report_sha256'] and report['status']=='passed','Wrong main checkpoint')
 current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
 need(current==report['source_sha256'] and len(current)==pins['expected_main_sources'],'Main source scope changed')
 stages_path=R/'verification/staged-drafts.json';stages=load(stages_path);stage_hash=sha(stages_path)
 need(len(stages)==pins['expected_stages'] and all('integrated_successor' in e for e in stages),'Main staging not finalized')
 mainrows=load(R/'verification/concise-dependencies-raw.json');mainnames={r['name'] for r in mainrows}
 ledger_path=R/'provenance/compact-dual-source-ledger.json';ledger_hash=sha(ledger_path);ledger=load(ledger_path);ledger_rows={e['id']:e for e in ledger['environments']}
 packages=[];allfiles=set();source_hashes=set()
 for spec in pins['packages']:
  P=R/'verification'/spec['directory'];mp=P/spec.get('manifest_filename','manifest.json');rp=P/'relocation.json';m=load(mp);rel=load(rp)
  need(sha(mp)==spec['manifest_sha256']==rel['manifest_sha256'],'Frozen future manifest changed: '+spec['id'])
  need(sha(rp)==spec['relocation_sha256'],'Relocation inventory changed')
  entries=rel['files'];need(isinstance(entries,list) and entries and len(entries)==spec['relocation_entries'],'Missing/changed relocation entries')
  need(len({e['path'] for e in entries})==len(entries),'Duplicate relocation target')
  need(len({e['original_path'] for e in entries})==len(entries),'Duplicate original path')
  rb={}
  for e in entries:
   target=R/e['path'];need(target.resolve().is_relative_to(P.resolve()) and not target.is_symlink(),'Relocation escapes own preserved directory')
   need(sha(target)==e['sha256'],'Preserved artifact changed: '+e['path'])
   original=Path(e['original_path']);need(original.is_absolute() and original.is_file() and not original.is_symlink() and sha(original)==e['sha256'],'Original private artifact changed: '+str(original))
   rb[str(target.relative_to(P))]=e['sha256'];allfiles.add(e['path'])
  need(rb[spec.get('manifest_filename','manifest.json')]==spec['manifest_sha256'],'Manifest not relocated')
  mf=m['files']
  if spec.get('manifest_files_shape','mapping')=='records':
   need(isinstance(mf,list) and all(set(e)=={'path','sha256','bytes'} for e in mf),'Malformed manifest records')
   need(len({e['path'] for e in mf})==len(mf),'Duplicate manifest records');manifest_files={e['path']:e['sha256'] for e in mf}
  else:
   need(isinstance(mf,dict),'Malformed manifest mapping');manifest_files=mf
  for p,h in manifest_files.items():
   need(not Path(p).is_absolute() and (P/p).resolve().is_relative_to(P.resolve()),'Manifest artifact path escapes')
   need(sha(P/p)==h and rb[p]==h,'Manifest artifact not preserved exactly: '+p)
  owned=load(P/spec.get('owned_file','owned-axioms.json'));routes=load(P/spec.get('routes_file','routes.json'))
  if isinstance(routes,dict):routes=list(routes.values())
  need(len(owned)==len({x['name'] for x in owned})==spec['owned_declarations'],'Future owned census changed')
  need(sum(x['kind']=='theorem' for x in owned)==spec['owned_theorems'],'Future theorem census changed')
  extra={}
  if spec.get('route_shape','roots')=='required_paths':
   root=spec['route_root'];need(root not in mainnames,'Future endpoint already promoted')
   need(len(routes)==len({r['target'] for r in routes})==spec['routes'],'Future required-path census changed')
   for item in routes:need(item['path'][0]==root and item['path'][-1]==item['target'],'Future path endpoints differ')
   need(all(r['forbidden_hits']==[] for r in owned),'Future full-owned exclusions failed')
   reverse=load(P/'reverse-import/owned-axioms.json')
   need({r['name']:r for r in reverse}=={r['name']:r for r in owned},'Import-order owned results differ')
   mixed=load(P/'mixed-import-comparison.json');need(mixed['status']=='passed' and mixed['both_import_orders_builtin_memo_equal'] and mixed['type_boundary_exactly_equal'],'Mixed-import contract failed')
   legacy=load(P/'legacy-domain-audit.json');need(legacy['status']=='passed' and legacy['raw_original_type_equal'] and legacy['universe_params_equal'] and legacy['old_completeness_excluded'] and legacy['builtin_memo_equal'],'Legacy domain proof boundary differs')
   need(len(legacy['owned'])==legacy['owned_count']==3 and all(r['kind']=='theorem' and set(r['axioms'])=={'Classical.choice','Quot.sound','propext'} for r in legacy['owned']),'Legacy compatibility ownership differs')
   boundary=load(P/'type-boundary.json');need(boundary['new_endpoint_type_axioms']==[] and set(boundary['old_endpoint_type_axioms'])=={'Classical.choice','Quot.sound','propext'},'Statement-type boundary differs')
   need('Nat.instTransOrd' in boundary['choice_path_avoiding_bounded_provider'],'Incidental implementation Choice path missing')
   extra={'compatibility_owned_declarations':3,'compatibility_owned_theorems':3,'compatibility_axioms':['Classical.choice','Quot.sound','propext'],'required_path_count':len(routes),'route_root_count':1,'route_measure':'Eight required paths from one completeness root, plus full-owned forbidden dependencies','both_import_orders_reconciled':True,'new_complete_type_axioms':[],'full_complete_axioms':sorted(next(r['axioms'] for r in owned if r['name']==root))}
  else:
   need(len(routes)==len({x['root'] for x in routes})==spec['routes'],'Future route census changed')
   for r in routes:
    need(r['root'] not in mainnames,'Future route promoted to main unexpectedly')
    need(r.get('passed',True) is True,'Future route reported failure')
    for item in r['required']:
     need(item['path'][0]==r['root'] and item['path'][-1]==item['target'],'Future required-path endpoints differ')
   extra={'required_forbidden_route_roots':len(routes),'route_measure':'Distinct roots with required and forbidden dependency gates'}
  for target in spec.get('unpromoted_source_targets',[]):
   need(ledger_rows[target]['concise_status']=='open-to-map','Future named assertion promoted unexpectedly: '+target)
  sources={str((P/p).relative_to(R)):sha(P/p) for p in spec['source_files']};source_hashes.update(sources.values())
  packages.append({'id':spec['id'],'preserved_directory':str(P.relative_to(R)),'manifest':str(mp.relative_to(R)),'manifest_sha256':sha(mp),'manifest_status':m['status'],'relocation':str(rp.relative_to(R)),'relocation_sha256':sha(rp),'source_sha256':sources,'relocated_files_checked':len(entries),'original_paths_rechecked':len(entries),'manifest_file_entries_checked':len(m['files']),'owned_declarations':len(owned),'owned_theorems':spec['owned_theorems'],'axiom_histogram':dict(Counter(','.join(sorted(x['axioms'])) or '[]' for x in owned)),**extra,'scope':spec['scope'],'current_main_or_stage_promotion':False,'evidence_sha256':{p:sha(P/p) for p in spec['evidence_files']}})
 need(not source_hashes.intersection(current.values()),'Future source bytes already in main')
 need(not source_hashes.intersection(e['sha256'] for e in stages),'Future source already in staging promotion')
 need(sha(ledger_path)==ledger_hash,'Source ledger changed during read')
 need(sha(stages_path)==stage_hash and sha(report_path)==pins['expected_main_report_sha256'],'Main metadata changed during read')
 need(all(sha(R/p)==h for p,h in current.items()),'Main source changed during read')
 result={'status':'future-package-relocation-and-manifest-check-passed','time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'root':str(R),'context_main_report_sha256':sha(report_path),'context_source_ledger_sha256':ledger_hash,'current_main_source_count':len(current),'packages':packages,'unique_relocated_files_checked':len(allfiles),'original_private_paths_rechecked':sum(p['original_paths_rechecked'] for p in packages),'current_staging_records_checked':len(stages),'future_route_roots_in_main':0,'main_or_stage_changes':False,'inputs_sha256':sha(args.inputs),'script_sha256':sha(Path(__file__)),'scope':'Read-only fresh hashes of every specified preserved manifest, manifest artifact, relocation record and original private counterpart, with measured owner/axiom and route-path inventories reconciled. No Lean build or dependency-graph audit rerun. These remain separately checked future packages, excluded from current source/staging/ledger promotion and main counts. This index is not a main final-state review.'}
 args.output.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'status':result['status'],'output':str(args.output),'sha256':sha(args.output),'packages':len(packages),'files':len(allfiles)}))
if __name__=='__main__':main()
