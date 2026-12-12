from pathlib import Path
from collections import Counter
import json,hashlib,datetime
D=Path(__file__).resolve().parent;R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();load=lambda p:json.loads(p.read_text())
source=D/'Concise/FrameCompletionExtension.lean';assert sha(source)=='8716367894a164fa13a8fbf914c1427044b83b5a8913fe0009c64e6c994b0e2c'
for n in ['Concise-FrameCompletionExtension','Signatures','Audit','ExportPredecessor','ExportCanonical']:
 result=load(D/(n+'-result.json'));assert result['status']=='passed' and result['returncode']==0
p=load(D/'preservation.json');assert p['status']=='passed' and len(p['rows'])==52 and all(all(r['checks'].values()) for r in p['rows'])
owned=load(D/'owned-axioms.json');routes=load(D/'routes.json');assert len(owned)==52 and sum(x['kind']=='theorem' for x in owned)==46 and len(routes)==7 and all(r['passed'] for r in routes)
inputs=load(D/'dependency-inputs.json')
for f,h in inputs['physical_dependency_artifacts'].items():assert not (D/f).is_symlink() and sha(D/f)==h
assert sha(R/'verification/concise-audit.json')==inputs['report_sha256']
foreign='Concise.FrameCompletion.numberLine.eq_1';raw=load(R/'verification/concise-dependencies-raw.json');assert not any(x['name']==foreign for x in raw)
foreign_row=next(x for x in owned if x['name']==foreign)
(D/'generated-owner-provenance.json').write_text(json.dumps({'name':foreign,'canonical_owner':'Concise.FrameCompletionExtension','predecessor_owner':'Concise.FrameCompletionExtensionDraft','absent_in_baseline_raw_inventory':True,'baseline_raw_inventory_sha256':sha(R/'verification/concise-dependencies-raw.json'),'baseline_main_report_sha256':inputs['report_sha256'],'kind':foreign_row['kind'],'axioms':sorted(foreign_row['axioms']),'independent_complete_expression_checks':p['shared_generated_name_complete_expression_checks'],'combined_import_export_census':103,'independent_export_census':[52,52],'scope':'The same generated equation has one shared name when both modules are imported. Independent environments preserve every declaration and compare the shared name exactly; no owner exception is allowed in the canonical contract.'},indent=2)+'\n')
files=['Concise/FrameCompletionExtension.lean','Concise/FrameCompletionExtension.olean','Concise/FrameCompletionExtensionDraft.lean','Concise/FrameCompletionExtensionDraft.olean',
 'dependency-inputs.json','baseline-audit.json','predecessor-manifest.json','predecessor-owned-axioms.json','predecessor-route-config.json','predecessor-source-signatures.json','predecessor-independent-source-review.json',
 'source-transform.json','source-signatures.json','scope.md','independent-source-review.json','owned-axioms.json','owned-contract.json','route-config.json','main-route-config.json','routes.json','preservation.json','raw-export-archives.json','predecessor-compiled-declarations.json.gz','canonical-compiled-declarations.json.gz','generated-owner-provenance.json',
 'run.py','LEAN_PATH','prepare_metadata.py','compare_preservation.py','archive_raw_exports.py','freeze_manifest.py']
for stem in ['Concise-FrameCompletionExtension','Signatures','Audit','ExportPredecessor','ExportCanonical']:
 files += [stem+'-result.json',stem+'.log']
 if not stem.startswith('Concise-'):files.append(stem+'.lean')
files += ['combined-export-owner-collision/'+x for x in ['ExportBoth.lean','ExportBoth.log','ExportBoth-result.json']]
manifest={'status':'private-canonical-strict-preservation-owned-axiom-routes-passed','time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'canonical_module':'Concise.FrameCompletionExtension','canonical_source_sha256':sha(source),'predecessor_source_sha256':p['predecessor_source_sha256'],'predecessor_manifest_sha256':sha(D/'predecessor-manifest.json'),
 'baseline_main_report_sha256':inputs['report_sha256'],'physical_baseline_compiled_artifacts':inputs['artifact_count'],
 'source_transformation':'Exact global namespace-only Concise.FrameCompletionExtensionDraft to Concise.FrameCompletionExtension. All other source bytes unchanged.',
 'source_named_declarations':24,'source_named_theorems':20,'owned_declarations':52,'owned_theorems':46,'full_required_forbidden_routes':7,
 'all_owned_builtin_memo_axioms_equal':True,'axiom_histogram':dict(Counter(','.join(sorted(x['axioms'])) or '[]' for x in owned)),
 'preservation':{'all_types_bodies_universes_kinds_axiom_sets':52,'normalization':p['normalization'],'raw_type_exact_after_namespace':p['raw_type_exact_after_namespace_count'],'raw_body_exact_after_namespace':p['raw_body_exact_after_namespace_count'],'export_method':p['export_method']},
 'generated_foreign_namespace_owner':{'name':foreign,'owner':'Concise.FrameCompletionExtension','kind':foreign_row['kind'],'axioms':sorted(foreign_row['axioms']),'baseline_absent':True,'no_ownership_exception':True},
 'raw_export_archives':load(D/'raw-export-archives.json'),
 'scope':'For precisely vector-calibrated O,X,r,O+X+r and O,X,t,O+X+t, transverse r,t supply an explicitly constructed complex-linear equivalence fixing the number line. No supplied E premise remains in existence/operation endpoints. Same input vectors, line incidence and original recursive Valid remain; target validity and projective outputs are derived. Existing ℂ division/module/frame calibration and full projective domain remain. No arbitrary-projective calibration, field elimination, Hermitian isometry, ball closure, event covariance or whole internal geometric certification.',
 'independent_scope_review_sha256':sha(D/'independent-source-review.json'),'main_source_or_cache_writes':False,
 'files':{n:sha(D/n) for n in files}}
(D/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps({'manifest_sha256':sha(D/'manifest.json'),'preservation_sha256':sha(D/'preservation.json'),'owned_contract_sha256':sha(D/'owned-contract.json'),'main_route_config_sha256':sha(D/'main-route-config.json'),'files':len(files)}))
