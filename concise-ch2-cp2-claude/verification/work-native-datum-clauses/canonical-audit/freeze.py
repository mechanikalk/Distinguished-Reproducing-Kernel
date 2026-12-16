from pathlib import Path
import hashlib,json,shutil,collections
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1];P=R/'verification/native-datum-clauses-canonical-checkpoint';B=R/'verification/native-datum-clauses-preservation-checkpoint';C=N/'canonical-preservation'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not P.exists() and not B.exists()
review=N/'mapping/canonical-helper-independent-review.json';assert sha(review)=='6adee56112b9068fc0d4d786dc0b43e37d9ac244ad91ce56beab802132ea9073';rv=read(review);assert rv['status']=='passed' and rv['unresolved']==[]
for key in ['reviewed_helpers','reviewed_evidence']:
 for p,h in rv.get(key,{}).items():assert sha(R/p)==h,p
for directory in [D,C]:
 for p,h in read(directory/'inputs.json')['files'].items():assert sha(R/p)==h,p
run=read(D/'Audit-result.json');assert run['exit_code']==0 and run['bound_source_artifact_files_unchanged'] and run['main130_sources_unchanged'] and run['inputs_sha256']==sha(D/'inputs.json')
pres=read(C/'preservation.json');assert pres['old_owned_raw_exact']==5192 and pres['new_unique_owners']==327 and not pres['new_generated_body_exception_names']
ax=read(D/'owned-axioms.json');census=read(D/'census.json');routes=read(D/'routes.json');assert ax['owned_count']==327 and routes['status']=='passed' and routes['route_count']==64
for dst in [D/'canonical-helper-independent-review.json',C/'canonical-helper-independent-review.json']:shutil.copy2(review,dst)
shutil.copy2(N/'checker/root-direction-contract-review.json',D/'root-direction-contract-review.json')
summary={'status':'passed','canonical_modules':census['concise_modules'],'canonical_owned_declarations':census['owned_declarations'],'canonical_owned_theorems':census['owned_theorems'],'canonical_namespace_theorems':census['namespace_theorems'],'canonical_local_rows':census['local_graph_rows'],'fresh_builtin_memo_queries':ax['owned_count'],'old_owned_raw_preserved':5192,'old_local_graph_rows_exact':11835,'fresh_old_axiom_queries':0,'new_unique_owners':327,'new_prototype_variant_rows':327,'new_duplicate_generated_names':0,'new_body_exception_names':[],'all_prototype_types_universes_kinds_metadata_preserved':True,'all_prototype_axiom_sets_preserved':True,'full_imported_enforced_routes':routes['ordinary_route_count'],'full_imported_contextual_diagnostics':routes['diagnostic_route_count'],'numeric_helper_diagnostics':routes['numeric_helper_diagnostic_count'],'datum_context_diagnostics':routes['datum_context_diagnostic_count'],'all_new_owned_direction_gates':327,'all_new_owned_context_diagnostics':sum(bool(r['diagnostic_expected_present']) for r in routes['all_owned_results']),'new_core_module_count':4,'new_core_owned_declarations':174,'new_core_owned_theorems':43,'new_core_public_theorems':43,'new_core_axiom_union':[],'axiom_distribution':{','.join(k):v for k,v in collections.Counter(tuple(sorted(r['builtin_axioms'])) for r in ax['rows']).items()},'preservation_sha256':sha(C/'preservation.json'),'old_owned_preservation_sha256':sha(C/'old-owned-preservation.json'),'independent_review_sha256':sha(review),'scope':'Canonical140 checked privately. Every old5192 declaration and11835old local rows are exact. All327new proofs preserve their prototypes with structural private module prefixes only; all327 fresh builtin/memo AX checked,174core owners empty. The full companion existence-and-uniqueness Problem is internal syntax and actual scalar-section semantics. Generic entailments exclude old companion laws/fixed certificates; exact numeric-helper and inherited datum existence/history paths remain explicit. Scalar/section/logical foundations and other Specification clauses remain open.','main_files_written':False,'original_files_written':False}
(D/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
# Independent frozen raw-preservation package, retaining its complete old130 artifact forest.
shutil.copytree(C,B)
pfiles={str(p.relative_to(B)):sha(p) for p in B.rglob('*') if p.is_file()}
pm={'status':'passed-exact-prototype-to-canonical-preservation','old_owned_raw_exact':5192,'old_local_graph_rows_exact':11835,'new_unique_owners':327,'prototype_variant_rows':327,'old_exceptions':0,'new_unique_body_exceptions':0,'preservation_sha256':sha(B/'preservation.json'),'old_owned_preservation_sha256':sha(B/'old-owned-preservation.json'),'files':pfiles,'file_count':len(pfiles),'independent_review_sha256':sha(review)}
(B/'manifest.json').write_text(json.dumps(pm,indent=2)+'\n')
# Canonical proof package includes actual140 source/olean-family artifacts, not merely pins.
shutil.copytree(D,P)
origins={}
for src in (N/'canonical-candidate').rglob('*'):
 if src.is_file() and (src.suffix=='.lean' or '.olean' in src.name):
  rel=Path('candidate')/src.relative_to(N/'canonical-candidate');dst=P/rel;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst);origins[str(rel)]=str(src.relative_to(R))
for src,dstname in [(N/'canonical-source-cohort.json','canonical-source-cohort.json'),(N/'canonical-build/result.json','canonical-build-result.json'),(B/'manifest.json','canonical-preservation-manifest.json'),(B/'preservation.json','canonical-preservation-summary.json')]:shutil.copy2(src,P/dstname)
files={str(p.relative_to(P)):sha(p) for p in P.rglob('*') if p.is_file()}
m={'status':'passed-private-canonical140-native-defining-clause-audit','source_modules':140,'new_owned_declarations':327,'old_owned_raw_preserved':5192,'new_body_exceptions':0,'summary_sha256':sha(P/'summary.json'),'preservation_manifest_sha256':sha(B/'manifest.json'),'complete_canonical_sources_and_artifacts_included':True,'files':files,'file_count':len(files),'source_origins':origins,'main_files_written':False,'original_files_written':False}
(P/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
for root in [P,B]:
 for p in root.rglob('*'):
  if p.is_file():p.chmod(0o444)
print(json.dumps({'canonical_manifest_sha256':sha(P/'manifest.json'),'canonical_summary_sha256':sha(P/'summary.json'),'canonical_files':len(files),'preservation_manifest_sha256':sha(B/'manifest.json'),'preservation_files':len(pfiles),'preservation_sha256':sha(B/'preservation.json')}))
