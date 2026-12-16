#!/usr/bin/env python3
"""Probe actual imports, isolate them, and audit an exported accepted cohort."""
from pathlib import Path
import argparse,collections,json,os,re,shutil,subprocess,sys,time
from cohort_common import sha,read,write,exact,digest

H=Path(__file__).resolve().parent
CURRENT_ATTEMPT=None

def invoke(lean,source,lp,area,phase,files):
 exact(files);env={**os.environ,'LEAN_PATH':lp}
 command=[str(lean),'-DwarningAsError=true',str(source)]
 inputs={'files':files,'command':command,'LEAN_PATH':lp}
 write(area/(phase+'-inputs.json'),inputs)
 started=time.monotonic();result={'status':'failed','exit_code':None};process=None
 try:
  with (area/(phase+'.log')).open('x') as log:
   process=subprocess.Popen(command,cwd=area,env=env,stdout=log,stderr=subprocess.STDOUT)
   write(area/(phase+'-process.json'),{'pid':process.pid,'command':command})
   print(json.dumps({'phase':phase,'pid':process.pid,'status':'running'}),flush=True)
   result['exit_code']=process.wait()
  assert result['exit_code']==0,f'{phase} Lean exit {result["exit_code"]}'
  exact(files);result.update({'status':'passed','bound_files_unchanged':True})
 except BaseException as e:
  if process is not None and process.poll() is None:
   process.terminate()
   try:process.wait(timeout=10)
   except subprocess.TimeoutExpired:process.kill();process.wait()
   result['exit_code']=process.returncode
  result['error']=f'{type(e).__name__}: {e}'
 finally:
  result.update({'seconds':time.monotonic()-started,'inputs_sha256':sha(area/(phase+'-inputs.json'))})
  write(area/(phase+'-result.json'),result);print(json.dumps({'phase':phase,**result}),flush=True)
 assert result['status']=='passed',result
 return result

def main():
 global CURRENT_ATTEMPT
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--cohort',required=True);p.add_argument('--audit-dir',default='audit');a=p.parse_args()
 cp=Path(a.cohort).resolve();C=cp.parent;c=read(cp)
 assert c['status']=='exported-complete-accepted-cohort-pending-owned-audit'
 export=read(C/'export-result.json');assert export['status']=='passed' and export['cohort_sha256']==sha(cp)
 assert len(c['modules'])==38 and len(c['audit_modules'])==39
 assert re.fullmatch(r'audit(?:_[0-9]+)?',a.audit_dir)
 A=C/a.audit_dir;assert not A.exists() or not any(A.iterdir()),'Preserve existing audit attempt'
 exact(c['bound_files'])
 for path,row in c['copy_bindings'].items():
  assert sha(path)==row['sha256']
  # Exported helper snapshots are historical evidence. A new audit attempt may
  # deliberately use a corrected helper, whose current bytes are separately
  # snapshotted and bound below. Mathematical source/artifact origins stay exact.
  if not Path(path).is_relative_to(C/'helpers'):assert sha(row['origin'])==row['sha256']
 A.mkdir(exist_ok=True);CURRENT_ATTEMPT=A;candidate=Path(c['candidate']);common=c['common_inputs'];lean=Path(common['lean']);prefix=Path(common['prefix']);stdlib=prefix/'lib/lean'
 files={**c['bound_files'],str(cp):sha(cp),str(C/'export-result.json'):sha(C/'export-result.json')}
 for path,row in c['copy_bindings'].items():files[path]=row['sha256']
 for helper in ['cohort_common.py','run_accepted_audit.py','AcceptedAudit.lean.template']:
  origin=H/helper;snapshot=A/'helper-snapshots'/helper;snapshot.parent.mkdir(exist_ok=True);shutil.copy2(origin,snapshot)
  assert sha(snapshot)==sha(origin);files[str(origin)]=sha(origin);files[str(snapshot)]=sha(snapshot)
 top=c['top_module'];assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',top)
 probe=A/'Probe.lean';probe_output=A/'probe-imported-modules.json'
 probe.write_text(f'''import {top}
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  IO.FS.writeFile {json.dumps(str(probe_output))} (Json.pretty <| toJson (env.header.moduleNames.map Name.toString))
''')
 files[str(probe)]=sha(probe)
 lp=':'.join([str(candidate)]+common['import_roots'])
 invoke(lean,probe,lp,A,'probe',dict(files))
 actual=read(probe_output);assert len(actual)==len(set(actual));assert not any(n.startswith(('Mathlib','Drk')) for n in actual)
 F=A/'imports';F.mkdir();bindings={};resolved=[];isolated_files={}
 for name in actual:
  assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',name),name
  rel=Path(name.replace('.','/')+'.olean')
  artifact=next((Path(root)/rel for root in lp.split(':') if (Path(root)/rel).is_file()),None)
  assert artifact is not None and str(artifact) in files,name
  assert sha(artifact)==files[str(artifact)]
  row={'module':name,'origin_artifact':str(artifact),'sha256':sha(artifact)}
  if artifact.is_relative_to(prefix):
   row['isolated_artifact']=str(artifact)
  else:
   source=artifact.with_suffix('.lean');assert str(source) in files and source.is_file(),('Missing bound source',name,str(source))
   paths=[source]+[q for suffix in ['', '.private', '.server']
     if (q:=Path(str(artifact)+suffix)).is_file()]
   bindings[name]={}
   for origin in paths:
    assert str(origin) in files and sha(origin)==files[str(origin)],origin
    suffix=origin.name[len(artifact.stem):]
    target=F/Path(name.replace('.','/')+suffix);target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(origin,target);assert sha(target)==sha(origin)
    bindings[name][suffix]={'origin':str(origin),'copy':str(target),'sha256':sha(target)}
    isolated_files[str(target)]=sha(target)
   row['isolated_artifact']=str(F/rel)
  resolved.append(row)
 write(A/'private-import-bindings.json',bindings);write(A/'resolved-probe-import-artifacts.json',{'rows':resolved,'missing':[]})
 template=(H/'AcceptedAudit.lean.template').read_text();namespace=c['namespace'];assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',namespace)
 owned='#[ '+', '.join('`'+n for n in c['audit_modules'])+' ]'
 source=A/'Audit.lean';source.write_text(template.replace('__TOP_MODULE__',top).replace('__ROOT_NAMESPACE__',namespace).replace('__AUDIT_DIRECTORY__',json.dumps(str(A))).replace('__OWNED_MODULES__',owned))
 audit_files={**files,**isolated_files}
 for q in [probe_output,A/'private-import-bindings.json',A/'resolved-probe-import-artifacts.json',A/'probe-inputs.json',A/'probe-result.json',A/'probe.log',source]:audit_files[str(q)]=sha(q)
 isolated_lp=str(F)+':'+str(stdlib)
 invoke(lean,source,isolated_lp,A,'audit',audit_files)
 imported=read(A/'imported-modules.json');assert set(imported)==set(actual),'Probe/final imported-module disagreement'
 final_resolved=[]
 for name in imported:
  rel=Path(name.replace('.','/')+'.olean');artifact=next((Path(root)/rel for root in isolated_lp.split(':') if (Path(root)/rel).is_file()),None)
  assert artifact is not None and str(artifact) in audit_files and sha(artifact)==audit_files[str(artifact)]
  final_resolved.append({'module':name,'artifact':str(artifact),'sha256':sha(artifact)})
 write(A/'resolved-import-artifacts.json',{'rows':final_resolved,'missing':[]})
 graph=read(A/'full-graph.json');nodes={r['name']:r for r in graph};assert len(nodes)==len(graph)
 assert all(r['kind'] not in {'missing','axiom'} and all(d in nodes for d in r['dependencies']) for r in graph)
 assert all(set(r['type_references'])|set(r['body_references'])<=set(r['dependencies']) for r in graph)
 assert not any(r['module'].startswith(('Mathlib','Drk')) for r in graph)
 providers={'NativeJointSpecificationCertificate','NativeJointSpecificationMeaning','NativeJointOutputExistenceCertificate','NativeJointCompanionCertificate','NativeJointRelationUniquenessCertificate','NativeJointAdjointCertificate','NativeJointFiniteAdjointCertificate'}
 assert not any(r['module'] in providers for r in graph)
 owned=read(A/'owned-axioms.json');rows=owned['rows'];inventory=read(A/'compiled-inventory.json')
 assert sorted(inventory)==sorted(r['name'] for r in rows) and len(set(inventory))==len(rows)==owned['owned_count']
 assert {r['name'] for r in rows}=={n for n,v in nodes.items() if v['module'] in c['audit_modules']}
 assert all(r['builtin_axioms']==r['memoized_axioms']==[] and r['equal'] for r in rows)
 rx=re.compile(re.escape(namespace)+r'\.cAccepted([0-9]+)$')
 node_theorems={int(m.group(1)):r for r in rows if (m:=rx.fullmatch(r['name']))}
 assert sorted(node_theorems)==list(range(569)) and all(r['kind']=='theorem' for r in node_theorems.values())
 def closure(name):
  seen=set();todo=[name]
  while todo:
   n=todo.pop()
   if n in seen:continue
   seen.add(n);todo.extend(nodes[n]['dependencies'])
  return seen
 specs={namespace+'.exact_raw_certificate':[c['root']['proof'],'Concise.NativeJointSpecificationLiteral.certificate'],namespace+'.emitted_root_accepted':[c['root']['typed_accepted'],'Concise.NativeJointStructuralComposition.close','Concise.NativeJointSentence.sentence'],namespace+'.accepted':[namespace+'.exact_raw_certificate',namespace+'.emitted_root_accepted','Concise.NativeJointCombinedCore.inferRule','Concise.NativeJointFiniteInference.inferRule','Concise.NativeJointSpecificationLiteral.certificate','Concise.NativeJointSentence.sentence']}
 routes={}
 for name,required in specs.items():
  seen=closure(name);assert set(required)<=seen,(name,set(required)-seen)
  routes[name]={'required':required,'closure_count':len(seen),'axioms':[],'modules':sorted({nodes[n]['module'] for n in seen}),'reachable_node_acceptance_theorems':sum(r['name'] in seen for r in node_theorems.values())}
 write(A/'root-routes.json',routes)
 summary={'status':'passed-all-owned-pure-compositional-audit','generated_modules':38,'supplemental_literal_data_modules':1,'owned_declarations':len(rows),'owned_theorems':sum(r['kind']=='theorem' for r in rows),'node_acceptance_verification_theorems':569,'category_counts':dict(collections.Counter(r['category'] for r in rows)),'all_owned_axiom_sets_empty':True,'graph_nodes':len(graph),'graph_edges':owned['graph_edges'],'actual_imports':len(imported),'all_actual_import_artifacts_bound':True,'no_mathlib_or_drk_imports':True,'no_prior_fixed_certificate_provider_dependencies':True,'root_routes':len(routes),'cohort_sha256':sha(cp),'audit_result_sha256':sha(A/'audit-result.json'),'scope':'Generated data and checker verification declarations for one exact fixed certificate; not a count of distinct mathematical propositions. Primitive geometric/scalar/logical foundations are not closed by this audit.'}
 write(A/'summary.json',summary);exact(audit_files)
 write(A/'policy-result.json',{'status':'passed','summary_sha256':sha(A/'summary.json'),'audit_result_sha256':sha(A/'audit-result.json')})
 print(json.dumps(summary,indent=2),flush=True)

if __name__=='__main__':
 try:main()
 except (AssertionError,KeyError,OSError,ValueError) as e:
  if CURRENT_ATTEMPT is not None:
   write(CURRENT_ATTEMPT/'policy-result.json',{'status':'failed','error':f'{type(e).__name__}: {e}'})
  print(json.dumps({'status':'rejected','error':f'{type(e).__name__}: {e}'}),file=sys.stderr);sys.exit(1)
