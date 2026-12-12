from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;Y=D.parent;R=D.parents[2];P=D/'checkpoint';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not P.exists()
assert sha(D/'NativeEqualityCodecs.lean')=='999d2e34cf1e2ec003fd2740a63a88c60a487e114d9de551969eb06b37300606'
for directory,inputs,result in [(D/'build-3','inputs.json','result.json'),(D,'audit-inputs.json','Audit-result.json'),(D,'checks-inputs.json','checks-result.json')]:
 run=read(directory/result);assert run['exit_code']==0 and run['inputs_sha256']==sha(directory/inputs) and run['bound_source_artifact_files_unchanged']
 for p,h in read(directory/inputs)['files'].items():assert sha(R/p)==h,p
assert read(D/'routes.json')['status']=='passed'
reviews=[Y/'independent-reviews/native-equality-codecs-source-review.json',Y/'independent-reviews/native-equality-codecs-evidence-supplement.json']
assert sha(reviews[0])=='e68a6ad1db17741f6d98c87f202abad3bfa33379a0b3c1df8d8b35aa8776dd58'
assert sha(reviews[1])=='626cb88121e8eedcda234daae48df62ee43356154f73ab2c69588dc6c8371150'
summary={'status':'passed-future-only-generic-equality-codecs','module':'NativeEqualityCodecs','source_sha256':sha(D/'NativeEqualityCodecs.lean'),'artifact_sha256':sha(D/'NativeEqualityCodecs.olean'),'owned_declarations':44,'owned_theorems':14,'fresh_builtin_memo_queries':44,'axiom_union':[],'full_graph_nodes':764,'all_owned_direction_checks':44,'selected_routes':11,'kernel_checked_probe_theorems':16,'proof_constructors_exercised':10,'complete_problem_fields':5,'unconditional_roundtrip_and_injectivity':True,'codec_source_unchanged_after_dependency_correction':True,'inherited_lookup_propext_failure_preserved':True,'scope':'Exact generic numeric codes for full equality Proof trees and complete universally quantified conditional Problems. Both codes decode fully before generic checking. Bounded parsing, complete fields and malformed/trailing-data rejection. All44 actual owners AX[] after explicit premise lookup correction; no semantic or kernel/frame target provider. This is private future work, not integrated into fixed140.','main_files_written':False,'original_files_written':False}
(D/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
files=[p for p in D.rglob('*') if p.is_file()];P.mkdir()
for src in files:
 dst=P/src.relative_to(D);dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst)
for stem in ['NativeEqualityCore','NativeEqualityProblemCore']:
 for ext in ['.lean','.olean']:
  src=Y/(stem+ext);dst=P/'dependencies-after'/(stem+ext);dst.parent.mkdir(exist_ok=True);shutil.copy2(src,dst)
for src in reviews:
 dst=P/'reviews'/src.name;dst.parent.mkdir(exist_ok=True);shutil.copy2(src,dst)
manifest={'status':'passed-complete-future-equality-codecs-package','summary_sha256':sha(P/'summary.json'),'files':{str(p.relative_to(P)):sha(p) for p in P.rglob('*') if p.is_file()},'main_files_written':False,'original_files_written':False}
manifest['file_count']=len(manifest['files']);(P/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p in P.rglob('*'):
 if p.is_file():p.chmod(0o444)
print(json.dumps({'manifest_sha256':sha(P/'manifest.json'),'summary_sha256':sha(P/'summary.json'),'file_count':manifest['file_count']}))
