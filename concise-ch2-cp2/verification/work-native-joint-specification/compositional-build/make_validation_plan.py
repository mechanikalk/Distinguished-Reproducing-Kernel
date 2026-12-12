#!/usr/bin/env python3
"""Prepare (but do not compile) independent root checks after every stage passes."""
from pathlib import Path
import argparse,hashlib,json,re,sys

D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
digest=lambda x:hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--accepted-plan',required=True);p.add_argument('--accepted-run-id',required=True);p.add_argument('--external-lean-path-file',required=True);a=p.parse_args()
 assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*',a.accepted_run_id),'Invalid run id'
 plan_path=Path(a.accepted_plan).resolve();plan=read(plan_path);assert plan['schema_version']==1
 run=D/'runs'/a.accepted_run_id;state=read(run/'state.json');root=plan['root'];stages=plan['modules']+plan['stages']
 assert {s['kind'] for s in plan['stages']} >= {'identity','closed_acceptance'}
 verified=[];common_seen=set()
 for stage in stages:
  record=state[stage['module']];result_path=Path(record['result']);assert sha(result_path)==record['result_sha256']
  r=read(result_path);assert r['status']=='passed' and r['exit_code']==0
  assert r['source_sha256']==stage['source_sha256']==sha(Path(plan['generated_root'])/stage['source'])
  inputs_path=result_path.parent/'inputs.json';assert sha(inputs_path)==r['inputs_sha256'];inputs=read(inputs_path)
  assert digest(inputs['key_data'])==r['input_key']==inputs['input_key']
  assert sha(inputs['source_snapshot'])==stage['source_sha256'];assert sha(result_path.parent/'output.log')==r['output_log_sha256']
  for path,h in {**inputs['dependency_artifacts'],**r['published_artifacts']}.items():assert sha(path)==h
  common=read(inputs['common_inputs']);assert digest(common)==inputs['common_inputs_sha256']
  if digest(common) not in common_seen:
   for path,h in {**common['toolchain_files'],**common['import_files']}.items():assert sha(path)==h
   common_seen.add(digest(common))
  verified.append({'module':stage['module'],'source_sha256':stage['source_sha256'],'result':str(result_path),'result_sha256':sha(result_path),'published_artifacts':r['published_artifacts']})
 literal=plan['original_literal'];assert sha(literal['source'])==literal['source_sha256'];assert sha(Path(literal['source']).with_suffix('.olean'))==literal['artifact_sha256']
 proof_name=root['proof'];target_name=root['target'];accepted_name=root['accepted'];namespace=plan['namespace']
 for name in [proof_name,target_name,accepted_name,namespace]:assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',name)
 accepted_module=next(s['module'] for s in plan['stages'] if s['kind']=='closed_acceptance')
 V=D/'validation'/a.accepted_run_id;V.mkdir(parents=True,exist_ok=False)
 module='NativeJointCompositionalRootValidation';source=V/(module+'.lean')
 source.write_text(f'''import {accepted_module}
import Lean

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointCompositionalRootValidation

theorem verify_raw_identity :
    {proof_name} = NativeJointSpecificationLiteral.certificate :=
  {namespace}.exact_raw_certificate

theorem verify_closed_elaboration :
    NativeJointElaboration.elaborateFormula [] NativeJointSentence.sentence =
      some {target_name} := rfl

theorem verify_original_checked_sentence :
    NativeJointStructuralChecker.check
      (NativeJointRuleUnion.infer NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule)
      NativeJointSpecificationLiteral.certificate NativeJointSentence.sentence = true :=
  {accepted_name}

end Concise.NativeJointCompositionalRootValidation

open Lean Elab Command in
run_cmd do
  for name in #[`Concise.NativeJointCompositionalRootValidation.verify_raw_identity,
      `Concise.NativeJointCompositionalRootValidation.verify_closed_elaboration,
      `Concise.NativeJointCompositionalRootValidation.verify_original_checked_sentence] do
    let axes ← collectAxioms name
    unless axes.isEmpty do
      throwError "Root validation has nonempty axiom dependencies: {{name}}: {{axes}}"
  logInfo "Verified exact raw proof, original closed sentence, and empty axiom dependencies"
''')
 out_plan={'schema_version':1,'status':'root-validation-prepared-not-compiled','generated_root':str(V),
           'toolchain':plan['toolchain'],'original_literal':literal,
           'parent_plan':str(plan_path),'parent_plan_sha256':sha(plan_path),'parent_state_sha256':sha(run/'state.json'),
           'verified_parent_stages':verified,
           'modules':[],'stages':[{'id':'validation','kind':'validation','module':module,'source':source.name,'source_sha256':sha(source),'dependencies':[]}]}
 (V/'build-plan.json').write_text(json.dumps(out_plan,indent=2)+'\n')
 roots=[str(run/'artifacts')]+Path(a.external_lean_path_file).read_text().strip().split(':')
 (V/'external-LEAN_PATH').write_text(':'.join(dict.fromkeys(roots))+'\n')
 print(json.dumps({'status':out_plan['status'],'plan':str(V/'build-plan.json'),'plan_sha256':sha(V/'build-plan.json'),'LEAN_PATH':str(V/'external-LEAN_PATH'),'source_sha256':sha(source),'parent_stages':len(verified)},indent=2))

if __name__=='__main__':
 try:main()
 except (AssertionError,KeyError,OSError,ValueError) as e:
  print(json.dumps({'status':'rejected','error':f'{type(e).__name__}: {e}'}),file=sys.stderr);sys.exit(1)
