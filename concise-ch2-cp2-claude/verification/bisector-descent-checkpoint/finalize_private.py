from pathlib import Path
import json,hashlib,shutil,datetime
D=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda n:json.loads((D/n).read_text())
for name in ['Concise/BisectorDescent-result.json','Audit-result.json','DraftExport-result.json','CanonicalExport-result.json']:assert read(name)['returncode']==0,name
review=Path('/private/tmp/CH2FrameExtensionIntegration/bisector-canonical-source-review.json');assert sha(review)=='b593692d892f3cf1d311dcf27e90bae286ceacd2575f7db997eff745c0549312';shutil.copyfile(review,D/'independent-source-review.json')
old={r['normalized_name']:r for r in read('draft-raw.json')};new={r['normalized_name']:r for r in read('canonical-raw.json')};assert len(old)==len(new)==20 and old.keys()==new.keys()
def alpha(e):
 if isinstance(e,list):
  out=[alpha(x) for x in e]
  if out and out[0] in ['lam','forall','let']:out[1]='_'
  return out
 return e
comparison=[]
for n in sorted(old):
 same={k:alpha(old[n][k])==alpha(new[n][k]) if k in ['type','value'] else old[n][k]==new[n][k] for k in ['type','value','universes','kind']}
 assert all(same.values()),(n,same)
 comparison.append({'name':n,**same,'raw_type_equal_including_binder_names':old[n]['type']==new[n]['type'],'raw_body_equal_including_binder_names':old[n]['value']==new[n]['value']})
axs=read('owned-axioms.json');oldaxs={r['name'].replace('Concise.BisectorDescentDraft','Concise.BisectorDescent'):r for r in read('scratch-owned-axioms.json')};assert len(axs)==20 and sum(r['kind']=='theorem' for r in axs)==15
contract={}
for r in axs:
 assert r['kind']==oldaxs[r['name']]['kind'] and sorted(r['axioms'])==sorted(oldaxs[r['name']]['axioms']);assert new[r['name']]['owner']==r['module']=='Concise.BisectorDescent'
 contract.setdefault(r['module'],{})[r['name']]={'kind':r['kind'],'axioms':sorted(r['axioms'])}
assert contract==read('owned-contract.json')
inv=read('source-inventory.json');assert len(inv)==16 and sum(r['kind']=='theorem' for r in inv)==11
log=(D/'Audit.log').read_text();assert 'All 20 owned declarations' in log and '5 routes passed' in log and 'error:' not in log and 'warning:' not in log
for r in inv:assert r['name'] in log
routes=read('routes.json');assert len(routes)==5 and all(r['passed'] for r in routes)
for m in read('preservation-map.json')['sources']:
 a=Path(m['scratch_path']);b=Path(m['canonical_path']);assert sha(a)==m['scratch_sha256'] and sha(b)==m['canonical_sha256'];t=a.read_text()
 for x,y in m['replacements']:t=t.replace(x,y)
 assert t==b.read_text()
result={'status':'passed','owned_count':20,'theorem_count':15,'all_types_bodies_universes_kinds_preserved':20,'all_axiom_sets_preserved':True,'generated_declarations_included':4,'generated_owner_deduplication':None,'normalization':'Exact namespace substitution for all constant and generated names. Raw exports omit Expr.mdata wrappers; comparison permits alpha-renaming of bound lam/forall/let names only, retaining binder info, all dependent types/values, dependent-let flags, universes and other expression structure. Both raw exports remain preserved.','declarations':comparison}
(D/'preservation.json').write_text(json.dumps(result,indent=2)+'\n')
files=['Concise/BisectorDescent.lean','Concise/BisectorDescent.olean','Concise/BisectorDescent-result.json','Concise/BisectorDescent.log','Audit.lean','Audit.olean','Audit.log','Audit-result.json','DraftExport.lean','DraftExport.olean','DraftExport.log','DraftExport-result.json','CanonicalExport.lean','CanonicalExport.olean','CanonicalExport.log','CanonicalExport-result.json','draft-raw.json','canonical-raw.json','owned-axioms.json','owned-contract.json','route-config.json','main-route-config.json','routes.json','source-inventory.json','source-scope.json','source-scope.md','preservation-map.json','preservation.json','scratch-manifest.json','scratch-owned-axioms.json','scratch-independent-source-review.json','independent-source-review.json','dependency-snapshot.json','LEAN_PATH','run.py','setup.py','prepare_audit.py','finalize_private.py']
manifest={'schema_version':1,'status':'passed-canonical-preservation','time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'canonical_source_sha256':{'Concise/BisectorDescent.lean':sha(D/'Concise/BisectorDescent.lean')},'scratch_source_sha256':'f83ebbae6a4f85a5ab3118e8c47777dc7af8cf402a3f1654f1d31d9ccb953f0e','scratch_manifest_sha256':sha(D/'scratch-manifest.json'),'owned_declarations':20,'owned_theorems':15,'owned_by_module':{'Concise.BisectorDescent':20},'source_named_signatures':16,'source_named_theorems':11,'source_named_definitions_including_abbrev':5,'all_owned_types_bodies_universes_preserved':20,'all_owned_axiom_sets_preserved':True,'all_owned_builtin_memo_equal':True,'required_forbidden_routes':5,'axiom_union':sorted({a for r in axs for a in r['axioms']}),'axiom_scope':'Standard inherited three only; no custom axioms or sorry. No empty-axiom geometry or whole internal certification claim.','generated_declarations_included':4,'generated_owner_deduplication':None,'strict_compile':read('Concise/BisectorDescent-result.json'),'audit_compile':read('Audit-result.json'),'source_target':'CDI:signed-polarity-and-bisectors:proposition:projective-descent-of-bisectors','source_span':[3995,3998],'source_scope':'Whole literal signed-carrier assertion, with original nonnull focus domain and every nonzero test point including isotropic rays. Actual projective zero locus and arbitrary three-representative equivalence.','internal_solution_membership':'not-certified','main_integration':'pending-root-fresh-combined-audit','files':{f:sha(D/f) for f in files}}
(D/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print('PASS manifest',sha(D/'manifest.json'));print('Exact raw types',sum(x['raw_type_equal_including_binder_names'] for x in comparison),'exact raw bodies',sum(x['raw_body_equal_including_binder_names'] for x in comparison))
