"""Read-only verification shared by the post-success export/audit helpers."""
from pathlib import Path
import hashlib,json,re

D=Path(__file__).resolve().parent;J=D.parent
RUNNER_SHA256='97abf460ebb38ef0ba089fe1d783a4ee8b3955ce823da24574206c6f30d888d4'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
digest=lambda x:hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def write(path,value):
 p=Path(path);p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')

def exact(files):
 for p,h in files.items():assert Path(p).is_file() and sha(p)==h,p

def verify_parent(plan_path,run_id):
 assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*',run_id),'Invalid run id'
 plan_path=Path(plan_path).resolve();plan=read(plan_path);assert plan['schema_version']==1
 stages=plan['modules']+plan['stages'];assert len(plan['modules'])==36 and len(stages)==38
 assert [s['kind'] for s in plan['stages']]==['identity','closed_acceptance']
 run=D/'runs'/run_id;state=read(run/'state.json');source_root=Path(plan['generated_root']).resolve()
 assert source_root.is_relative_to(J)
 bound={str(plan_path):sha(plan_path),str(run/'state.json'):sha(run/'state.json')};verified=[];common=None
 invocation=sorted(p for p in (run/'invocations').iterdir() if p.is_dir() and p.name.isdecimal())[-1]
 terminal=read(invocation/'result.json')
 assert terminal['status']=='passed' and terminal['processed_stages']==terminal['total_stages']==38
 assert terminal['plan_sha256']==sha(plan_path) and terminal['all_visible_import_artifacts_bound_and_unchanged']
 assert sha(invocation/'runner.py')==RUNNER_SHA256
 for p in [invocation/'result.json',invocation/'runner.py',invocation/'plan.json']:bound[str(p)]=sha(p)
 for stage in stages:
  name=stage['module'];assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',name)
  record=state[name];rp=Path(record['result']);assert rp.is_relative_to(run/'attempts') and sha(rp)==record['result_sha256']
  r=read(rp);assert r['status']=='passed' and r['exit_code']==0 and r['bound_source_and_import_artifacts_unchanged']
  ip=rp.parent/'inputs.json';i=read(ip);assert sha(ip)==r['inputs_sha256'] and digest(i['key_data'])==r['input_key']==i['input_key']
  source=source_root/stage['source'];snapshot=Path(i['source_snapshot'])
  assert sha(source)==sha(snapshot)==stage['source_sha256']==r['source_sha256']
  assert i['stage']['module']==name and i['stage']['source_sha256']==stage['source_sha256']
  assert sha(rp.parent/'output.log')==r['output_log_sha256']
  c=read(i['common_inputs']);assert digest(c)==i['common_inputs_sha256']
  assert c['runner_sha256']==RUNNER_SHA256 and c['flags']==['-DwarningAsError=true']
  if common is None:
   common=c;exact({**c['toolchain_files'],**c['import_files']})
   bound.update(c['toolchain_files']);bound.update(c['import_files'])
  else:assert digest(c)==digest(common),'Different external environments across accepted stages'
  artifacts=r['published_artifacts'];assert artifacts
  assert all(Path(p).is_relative_to(run/'artifacts') for p in artifacts)
  expected=run/'artifacts'/Path(name.replace('.','/')+'.olean');assert str(expected) in artifacts
  exact({**artifacts,**i['dependency_artifacts']});bound.update(artifacts);bound.update(i['dependency_artifacts'])
  for p in [rp,ip,rp.parent/'output.log',source,snapshot,Path(i['common_inputs'])]:bound[str(p)]=sha(p)
  verified.append({'module':name,'kind':stage.get('kind','chunk'),'node_ids':stage.get('node_ids',[]),'source':str(source),'source_snapshot':str(snapshot),'source_sha256':stage['source_sha256'],'artifact':str(expected),'artifact_sha256':sha(expected),'artifacts':artifacts,'result':str(rp),'result_sha256':sha(rp),'inputs_sha256':sha(ip)})
 assert common is not None
 lit=plan['original_literal'];source=Path(lit['source']);artifact=source.with_suffix('.olean')
 assert sha(source)==lit['source_sha256'] and sha(artifact)==lit['artifact_sha256']
 for p in [source,artifact]:bound[str(p)]=sha(p)
 assert sha(plan['emission_source'])==plan['emission_source_sha256'];bound[plan['emission_source']]=sha(plan['emission_source'])
 assert sha(plan['toolchain']['executable'])==plan['toolchain']['sha256']
 node_ids=[n for s in stages for n in s.get('node_ids',[])];assert sorted(node_ids)==list(range(569)) and len(set(node_ids))==569
 return {'plan':plan,'plan_path':str(plan_path),'plan_sha256':sha(plan_path),'run':str(run),'verified_stages':verified,'original_literal':lit,'common_inputs':common,'bound_files':bound}
