from pathlib import Path
import hashlib,json,shutil,collections
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1];P=R/'verification/native-companion-checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not P.exists()
run=read(D/'Audit-result.json');assert run['exit_code']==0 and run['inputs_sha256']==sha(D/'inputs.json') and run['bound_source_artifact_files_unchanged'] and run['main130_sources_unchanged']
for p,h in read(D/'inputs.json')['files'].items():assert sha(R/p)==h,p
ax=read(D/'owned-axioms.json');routes=read(D/'routes.json');assert ax['owned_count']==106 and routes['status']=='passed' and routes['route_count']==46
reviews=[N/'mapping/root-module-auditor-independent-review.json',N/'checker/root-direction-contract-review.json']
assert sha(reviews[0])=='4edeed995ab0171faf8d37f74eca7bb9db6614f554cf924309f5d8d6c179fd8f'
assert sha(reviews[1])=='6d4032517cf899b9779972c4902169719f8ba28c9953ec5c5089c17d2c50f364'
summary={'status':'passed','source_modules':5,'owned_declarations':106,'owned_theorems':sum(r['kind']=='theorem' for r in ax['rows']),'fresh_builtin_memo_queries':106,'core_owned_axioms_empty':25,'all_owned_direction_gates':106,'full_imported_enforced_routes':29,'full_imported_contextual_diagnostics':17,'numeric_index_helper_diagnostics':7,'inherited_datum_existence_history_diagnostics':10,'actual_full_imported_graph_nodes':ax['graph_nodes'],'all16_historical_frame_theorem_suppliers_monitored':True,'generic_full_of_accepted_and_accepted_sound_old_frame_suppliers':[],'generic_full_of_accepted_and_accepted_sound_fixed_certificate_suppliers':[],'axiom_distribution':{','.join(k):v for k,v in collections.Counter(tuple(sorted(r['builtin_axioms'])) for r in ax['rows']).items()},'scope':'The full guarded existential-and-unique companion problem is interpreted in actual scalar sections and obtained from arbitrary checked certificates/codes. Source and packet conclusions avoid historical companion mathematical laws; exact numeric index helper is reported. Existence/history retain13 original frame suppliers through existing datum construction. Scalar/section/logical foundations and the remaining Specification clauses stay open.','main130_sources_unchanged':True,'main_files_written':False,'original_files_written':False}
(D/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
P.mkdir();shutil.copytree(D,P/'audit')
records=[]
for stem in ['NativeCompanionCore','NativeCompanionMeaning','NativeUniquePairInterpretation','NativeUniquePairMembership','NativeCompanionMembership']:
 for ext in ['.lean','.olean']:
  src=N/'companion'/(stem+ext);dst=P/'sources'/(stem+ext);dst.parent.mkdir(exist_ok=True);shutil.copy2(src,dst);records.append({'origin':str(src.relative_to(R)),'copy':str(dst.relative_to(P)),'sha256':sha(src)})
for a in ['core-build-1','meaning-build-1','meaning-build-2','interpretation-build-1','interpretation-build-2','membership-build-1','companion-membership-build-1','companion-membership-build-2']:
 shutil.copytree(N/'companion'/a,P/'builds'/a)
for src in reviews+[N/'reviews'/f for f in ['InspectFrameHelper.lean','frame-helper-inspection-inputs.json','frame-helper-inspection-result.json','frame-helper-inspection.log','companion-membership-direction-risk.json']]:
 dst=P/'reviews'/src.name;dst.parent.mkdir(exist_ok=True);shutil.copy2(src,dst)
(P/'source-artifact-records.json').write_text(json.dumps(records,indent=2)+'\n')
(P/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
files={str(p.relative_to(P)):sha(p) for p in P.rglob('*') if p.is_file()}
manifest={'status':'passed-complete-root-five-companion-package','source_modules':5,'owned_declarations':106,'fresh_builtin_memo_queries':106,'summary_sha256':sha(P/'summary.json'),'files':files,'file_count':len(files),'original_audit_result_sha256':sha(D/'Audit-result.json'),'complete_proof_sources_and_artifacts_included':True,'main_files_written':False,'original_files_written':False}
(P/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p in P.rglob('*'):
 if p.is_file():p.chmod(0o444)
print(json.dumps({'package':str(P),'manifest_sha256':sha(P/'manifest.json'),'summary_sha256':sha(P/'summary.json'),'file_count':len(files)}))
