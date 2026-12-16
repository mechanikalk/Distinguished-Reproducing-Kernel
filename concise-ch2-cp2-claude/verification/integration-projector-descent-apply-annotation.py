from pathlib import Path
import hashlib,json,copy,re,argparse
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');D=Path('/private/tmp/CH2ProjectorCertificateIntegration');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(D/'projector-descent-annotation-plan.json')=='8f770a064fa63ad1a75dd388e8e62cd89e5cd6c4e62ac0d4641741dd91047fab'
plan=json.loads((D/'projector-descent-annotation-plan.json').read_text());src=D/plan['proposed_object_file'];assert sha(src)==plan['proposed_object_sha256'];obj=json.loads(src.read_text())
rp=R/'verification/concise-audit.json';report=json.loads(rp.read_text());assert report['status']=='passed';current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]};assert report['source_sha256']==current and sha(R/'scripts/check_concise.py')==report['audit_script_sha256'];assert all(sha(R/p)==h for p,h in report['audit_helpers_sha256'].items());assert all(current[p]==h for p,h in plan['current_source_sha256'].items())
assert sha(R/plan['target_source_path'])==plan['target_source_sha256'];assert report['original_snapshot']['unchanged'] and report['copied_drk_snapshot']['unchanged']
dependencies=json.loads((R/report['dependency_report']).read_text());assert all(sha(R/p)==h for p,h in dependencies['reachable_source_sha256'].items())
rows={x['name']:x for x in dependencies['declarations']}
assert sha(D/'integration-route-config.json')==plan['route_config_sha256']
config=json.loads((D/'integration-route-config.json').read_text())
for name,spec in config.items():
 routes=report['certificate_route_audit'] if name.startswith('Concise.ProjectorCertificate') else report['geometric_construction_audit']['routes'];assert name in routes
 local=lambda xs:{n for n in xs if n.startswith(('Concise.','Drk.'))}
 assert set(routes[name]['required_present'])==local(spec['required']);assert set(routes[name]['forbidden_absent'])==local(spec['forbidden'])

def validate(x):
 if isinstance(x,dict):
  if 'declaration' in x and 'path' in x:
   n=x['declaration'];row=rows[n];assert row['module'].replace('.','/')+'.lean'==x['path'];assert row['axioms_audited'] and set(row['axioms'])<={'propext','Classical.choice','Quot.sound'}
   line=(R/x['path']).read_text().splitlines()[x['line']-1];assert re.search(r'\b(?:theorem|def|abbrev)\s+'+re.escape(n.rsplit('.',1)[-1])+r'(?:\s|[:({]|$)',line),n
  for v in x.values():validate(v)
 elif isinstance(x,list):
  for v in x:validate(v)
validate(obj)
p=R/'provenance/compact-dual-source-ledger.json';before=json.loads(p.read_text());ledger=copy.deepcopy(before);entry=next(e for e in ledger['environments'] if e['id']==plan['target_record_id']);assert entry['statement_sha256']==plan['target_statement_sha256'];preserve=plan['preserve_exactly'];assert entry['concise_status']==preserve['concise_status'];assert len(entry['covered_components'])==preserve['covered_component_count'];assert entry['correspondence']['internal_solution_membership']==preserve['internal_solution_membership'];assert 'internal_factor_component' not in entry['correspondence'];entry['correspondence']['internal_factor_component']=obj
review='verification/integration-projector-descent-factor-scope.md';assert sha(R/review)=='adca4dcb88b210ac790e404624b2278b6f6f1dcce04b094e0d340922e4fb35e9';obj['source_review']=review;obj['source_review_sha256']=sha(R/review);obj['verification_report']='verification/concise-audit.json';obj['verification_report_sha256']=sha(rp)
expected=copy.deepcopy(ledger);e=next(e for e in expected['environments'] if e['id']==plan['target_record_id']);del e['correspondence']['internal_factor_component'];assert expected==before
parser=argparse.ArgumentParser();parser.add_argument('--apply',action='store_true');args=parser.parse_args()
if args.apply:p.write_text(json.dumps(ledger,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'applied':args.apply,'target':plan['target_record_id'],'whole_internal_status':'not-certified','whole_count_change':0,'source_component_count_change':0,'report_sha256':sha(rp),'annotation_sha256':sha(src)},indent=2))
