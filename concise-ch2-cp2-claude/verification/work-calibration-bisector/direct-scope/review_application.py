"""Independent exact-input and nineteen-target dry-run review; no main writes."""
from pathlib import Path
import ast, copy, hashlib, json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q=R/'verification/work-calibration-bisector';D=Q/'direct-scope';B=R/'verification/calibration-bisector-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());digest=lambda b:hashlib.sha256(b).hexdigest()
pins=read(Q/'application-inputs.json');candidate=read(Q/'application-inputs-candidate.json')
assert sha(Q/'application-inputs.json')=='328760a417b50a63761cc64bcb2093175781d449093a25a497d6a9242736dc40'
assert sha(Q/'apply_candidates.py')=='03961d9dd6dc28b7d1dcad6e5621687b365aae87e9cc16818eef48cdec4f9805'
assert sha(Q/'application-inputs-candidate.json')=='33f46ab7228ac9012c98936a7397061ad487b2b3cbb4d5ef85287f7bc59adf33'
assert pins['ready'] is True and candidate['ready'] is False
restored=copy.deepcopy(pins);restored['ready']=False
extra=set(restored['files'])-set(candidate['files']);assert extra=={pins['checker_review']}
assert restored['files'].pop(pins['checker_review'])==sha(Path(pins['checker_review']))
assert restored==candidate
for p,h in pins['files'].items():
    f=Path(p);assert f.is_file() and not f.is_symlink() and f.resolve().is_relative_to(R) and sha(f)==h,p
assert len(pins['files'])==295
review=read(Path(pins['checker_review']));assert review['status']=='passed'
assert sha(Path(pins['checker_review']))=='e2b19b3752af7bfed8a0609da7af8bb7492b079a68aba833dabf7e4c7e077611'
assert review['reviewed_checker_sha256']==sha(Q/'check_concise.py')
assert review['reviewed_exporter_sha256']==sha(Q/'ExportConciseDependencies.lean')
baseline=read(B/'verification/concise-audit.json');baseline_manifest=read(B/'manifest.json')
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
assert current==baseline['source_sha256'] and len(current)==106
for n in ['verification/concise-audit.json','scripts/check_concise.py','scripts/verification/ExportConciseDependencies.lean','verification/staged-drafts.json']:
    assert sha(R/n)==baseline_manifest['files'][n]
source_targets={'Concise/ProjectiveFrameCalibration.lean','Concise/BisectorReadouts.lean','Concise/PairingPreservingMaps.lean','Concise/ConstructiveScopeCompleteness.lean','Concise/ConstructiveScopeLegacy.lean'}
assert len(pins['sources'])==5 and {x['target'] for x in pins['sources']}==source_targets
changes={}
for x in pins['sources']:
    assert not (R/x['target']).exists();assert sha(Path(x['source']))==x['sha256'];assert pins['files'][x['source']]==x['sha256']
    changes[x['target']]=Path(x['source']).read_bytes()
repl=pins['replacement'];assert repl['target']=='Concise/ConstructiveCompleteness.lean'
manifest=read(R/repl['manifest']);assert sha(R/repl['manifest'])==repl['manifest_sha256']=='a561ebed34b12f0fa5ad9bdd3940f85fcd24169aba4aca2cc914b9fed886b025'
assert manifest['source']=={'path':repl['target'],'sha256':repl['sha256'],'baseline_sha256':repl['before_sha256']}
assert current[repl['target']]==repl['before_sha256'] and sha(Path(repl['source']))==repl['sha256']
changes[repl['target']]=Path(repl['source']).read_bytes()
expected_stages={'staging/ProjectiveFrameCalibrationDraft.lean':'Concise/ProjectiveFrameCalibration.lean','staging/BisectorReadoutsDraft.lean':'Concise/BisectorReadouts.lean','staging/PairingPreservingMapsDraft.lean':'Concise/PairingPreservingMaps.lean','staging/ConstructiveScopeCompletenessDraft.lean':'Concise/ConstructiveScopeCompleteness.lean','staging/ConstructiveScopeLegacyDraft.lean':'Concise/ConstructiveScopeLegacy.lean','staging/CompletenessScopeRouteDraft.lean':repl['target']}
assert len(pins['drafts'])==6 and {x['target']:x['intended_successor'] for x in pins['drafts']}==expected_stages
stages=read(R/'verification/staged-drafts.json');assert len(stages)==84 and all('integrated_successor' in x for x in stages)
for x in pins['drafts']:
    assert not (R/x['target']).exists() and x['target'] not in changes
    assert sha(Path(x['source']))==x['sha256'] and sha(R/x['verification_manifest'])==x['verification_manifest_sha256']
    assert pins['files'][str(R/x['verification_manifest'])]==x['verification_manifest_sha256']
    changes[x['target']]=Path(x['source']).read_bytes()
    stages.append({'path':x['target'],'sha256':x['sha256'],'source_copy':x['source'],'status':'checked-staging-only-main-integration-pending','scope':x['scope'],'verification_manifest':x['verification_manifest'],'intended_successor':x['intended_successor']})
assert len(stages)==90 and len({x['path'] for x in stages})==90
entry=(R/'Concise.lean').read_text();marker='\n/-! Concise checked interface';assert entry.count(marker)==1
imports=''.join('\nimport '+x['target'][:-5].replace('/','.') for x in pins['sources'])
changes['Concise.lean']=entry.replace(marker,imports+'\n'+marker).encode()
changes['scripts/check_concise.py']=(Q/'check_concise.py').read_bytes()
changes['scripts/verification/ExportConciseDependencies.lean']=(Q/'ExportConciseDependencies.lean').read_bytes()
changes['verification/staged-drafts.json']=(json.dumps(stages,indent=2)+'\n').encode()
expected_tops={'verification/integration-projective-frame-calibration.json','verification/integration-bisector-readouts.json','verification/integration-constructive-scope-completeness.json'}
assert len(pins['top_manifests'])==3 and {x['target'] for x in pins['top_manifests']}==expected_tops
for x in pins['top_manifests']:
    assert not (R/x['target']).exists() and x['target'] not in changes and sha(Path(x['source']))==x['sha256']
    data=read(Path(x['source']));additions=x.get('additions',{})
    expected={'proof_replacement':{'path':repl['manifest'],'sha256':repl['manifest_sha256']}} if x['target'].endswith('integration-constructive-scope-completeness.json') else {}
    assert additions==expected and not set(additions)&set(data)
    data.update(additions);changes[x['target']]=(json.dumps(data,indent=2)+'\n').encode()
assert len(changes)==19
assert set(changes)==source_targets|{repl['target'],'Concise.lean','scripts/check_concise.py','scripts/verification/ExportConciseDependencies.lean','verification/staged-drafts.json'}|set(expected_stages)|expected_tops
assert all((R/p).resolve().is_relative_to(R) and not (R/p).is_symlink() for p in changes)
prepared=read(Q/'application-prepared.json')
assert prepared['status']=='prepared' and prepared['before_sources']==current
assert prepared['changes']=={p:digest(b) for p,b in changes.items()}
assert prepared['application_inputs_sha256']==sha(Q/'application-inputs.json')
assert (prepared['new_modules'],prepared['existing_proof_replacements'],prepared['stages'],prepared['previous_stages'],prepared['new_top_manifests'])==(5,1,90,84,3)
# Static guard placement: dry run returns before actual writes, and actual writes follow exactreview checks.
tree=ast.parse((Q/'apply_candidates.py').read_text());main=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='main')
applyguard=next(n for n in main.body if isinstance(n,ast.If) and isinstance(n.test,ast.UnaryOp) and isinstance(n.test.operand,ast.Attribute) and n.test.operand.attr=='apply')
reviewload=next(n for n in main.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='application_review' for t in n.targets))
write=next(n for n in main.body if isinstance(n,ast.For) and any(isinstance(x,ast.Attribute) and x.attr=='write_bytes' for x in ast.walk(n)))
assert applyguard.lineno<reviewload.lineno<write.lineno
result={'status':'passed','application_inputs_sha256':sha(Q/'application-inputs.json'),'application_script_sha256':sha(Q/'apply_candidates.py'),'dry_run_plan_sha256':sha(Q/'application-prepared.json'),'review_script_sha256':sha(Path(__file__)),'checked_immutable_pins':len(pins['files']),'prepared_write_targets':19,'new_modules':5,'existing_statement_preserving_proof_replacements':1,'new_drafts':6,'staged_total':90,'new_top_manifests':3,'expected_linked_total_after_finalization':39,'main_sources_before':106,'expected_main_sources_after':111,'source_and_stage_targets_unique_disjoint':True,'all_planned_target_bytes_reconstructed_and_equal':True,'main_unchanged_at_review':True,'scope':'Read-only independent validation of exactfinalinputs,295immutablepins,approvedsource/proofreplacement correspondence andall19prepared targetbytehashes. No main writes or freshcombinedLean/audit claim; application is authorized internal work followed bymandatoryfreshmain verification.'}
(D/'application-review.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':'passed','review_sha256':sha(D/'application-review.json'),'prepared_targets':len(changes)}))
