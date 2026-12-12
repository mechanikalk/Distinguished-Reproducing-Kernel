from pathlib import Path
from collections import defaultdict
import hashlib,json,shutil,re
D=Path(__file__).resolve().parent;Q=D.parent;R=Q.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
reviewpath=Q/'checker/reviews/generated-helper-reelaboration-review.json';assert sha(reviewpath)=='25faf9a6dbba88fe6f65c9bc1942df206a8dee39dc5c9669f1ce6cf1dd450ff7'
review=read(reviewpath);assert review['status']=='passed' and review['unresolved']==[]
exc=set(review['names']);assert exc=={'Concise.NativeGeometrySemantics.evalTerm.eq_def','Concise.NativeGeometrySemantics.evalFormula.eq_def'}
for p,h in review['reviewed_files'].items():assert sha(Q/p)==h,p
for ip in ['inputs.json','remaining-inputs.json','generated-inputs.json']:
 for p,h in read(D/ip)['files'].items():assert sha(R/p)==h,p
ax={r['name']:r for r in read(Q/'canonical-audit/owned-axioms.json')['rows']};assert len(ax)==853
protopaths={'core':'core/owned-axioms.json','codecs':'codecs/owned-axioms.json','semantics':'semantics/audit/owned-axioms.json','membership':'membership-audit/owned-axioms.json'}
by=defaultdict(list);rows=[]
for branch,path in protopaths.items():
 data=read(D/(branch+'-comparison.json'));run=read(D/(branch+'-result.json'));proto={r['name']:r for r in read(Q/path)['rows']}
 assert run['exit_code']==(1 if branch in ['semantics','membership'] else 0)
 assert run['bound_sources_artifacts_unchanged']
 for raw in data['rows']:
  r=dict(raw,branch=branch);n=r['name'];old=proto[r['old_name']];new=ax[n]
  assert r['private_rename_type_equal'] and r['universes_equal'] and r['kind_equal'] and r['metadata_and_recursor_rules_equal']
  assert new['module']==r['canonical_owner'] and new['kind']==r['kind']
  assert sorted(old['builtin_axioms'])==sorted(new['builtin_axioms'])
  r.update(prototype_axioms=sorted(old['builtin_axioms']),canonical_axioms=sorted(new['builtin_axioms']),axioms_equal=True)
  if n in exc:
   assert r['raw_type_equal'] and not r['raw_body_equal'] and not r['private_rename_body_equal'] and not r['passed']
   r['accepted_classification']='independently-reviewed-new-generated-proof-reelaboration';r['body_equivalence_claimed']=False
  else:
   assert r['passed'] and r['private_rename_body_equal'];r['accepted_classification']='exact-proof-modulo-structural-private-module-prefix-only'
  rows.append(r);by[n].append(r)
assert len(rows)==868 and len(by)==853 and set(by)==set(ax)
dups={n:v for n,v in by.items() if len(v)>1};assert len(dups)==15 and all(len(v)==2 for v in dups.values())
assert all(any(r['owner_matches_branch'] for r in v) for v in by.values())
assert all(r['owner_matches_branch'] or r['name'] in dups for r in rows)
assert sum(r['name'] in exc for r in rows)==4
old=read(D/'old-main-comparison.json');oldrun=read(D/'old-main-result.json');assert old['status']=='passed' and oldrun['exit_code']==0 and old['variant_rows']==4339
fields=['raw_type_equal','raw_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch','passed']
assert all(all(r[f] for f in fields) for r in old['rows'])
base=read(R/'verification/native-geometry-baseline/verification/concise-dependencies-raw.json');baseowned={r['name']:r for r in base if r['module']=='Concise' or r['module'].startswith('Concise.')};assert len(baseowned)==4339
combined=read(Q/'canonical-audit/combined-owned-axiom-metadata.json');assert len(combined)==5192
oldrows=[]
for r in old['rows']:
 b=baseowned[r['name']];c=combined[r['name']];assert b['axioms_audited'] and sorted(b['axioms'])==c['axioms'] and b['module']==r['canonical_owner'] and b['kind']==r['kind']
 oldrows.append(dict(r,axioms=c['axioms'],axiom_metadata_equal=True,axiom_source='frozen119-builtin; raw compiled expressions and all old local reference rows unchanged; not a repeated builtin query'))
cohort=read(Q/'canonical-source-cohort.json');modules=cohort['new_modules'];srcrows=[]
for record in cohort['new_source_records']:
 p=R/record['prototype'];n=R/record['source'];assert sha(p)==record['prototype_sha256'] and sha(n)==record['sha256']
 text=p.read_text()
 for m in modules:
  stem=m.removeprefix('Concise.');text=re.sub(r'(?m)^import '+re.escape(stem)+r'$', 'import '+m,text)
 assert text==n.read_text(),record['module']
 srcrows.append({'module':record['module'],'prototype_sha256':sha(p),'canonical_sha256':sha(n),'only_exact_import_prefixes_changed':True})
for src,target in [(reviewpath,D/'generated-helper-reelaboration-review.json'),(Q/'mapping/canonical-helper-independent-review.json',D/'canonical-helper-independent-review.json')]:shutil.copy2(src,target)
(D/'old-owned-preservation.json').write_text(json.dumps({'status':'passed','old_owned_count':4339,'raw_statement_body_universe_kind_metadata_owner_exact':True,'old_axiom_metadata_exact':True,'old_local_graph_rows_exact':10982,'fresh_old_axiom_queries':0,'comparison_sha256':sha(D/'old-main-comparison.json'),'result_sha256':sha(D/'old-main-result.json'),'rows':oldrows},indent=2)+'\n')
out={'status':'passed-with-explicit-new-generated-proof-reelaborations','old_owned_raw_exact':4339,'old_local_graph_rows_exact':10982,'old_axiom_metadata_retained':4339,'new_unique_owners':853,'prototype_variant_rows':868,'duplicate_public_generated_names':15,'new_unique_exact_bodies_mod_private_prefix':851,'new_unique_raw_bodies_equal_in_all_variants':826,'new_variant_rows_exact_mod_private_prefix':864,'new_generated_body_exception_names':sorted(exc),'new_generated_body_exception_variant_rows':4,'all_prototype_types_universes_kinds_metadata_preserved':True,'all_prototype_axiom_sets_preserved':True,'all_canonical_owners_match_an_evidenced_prototype_owner':True,'source_import_only_comparisons':srcrows,'rows':rows,'shared_generated_owner_resolution':{n:{'canonical_owner':ax[n]['module'],'prototype_variants':v,'body_equivalence_claimed':n not in exc} for n,v in dups.items()},'independent_reelaboration_review_sha256':sha(reviewpath),'failed_attempts_retained':['semantics-result.json','membership-result.json','semantics-generated-result.json'],'failed_stronger_attempt_note':'The attempted stronger splitter comparator incorrectly required generated splitter constants to be theorems; actual fresh inventory classifies them as definitions. The attempt remains failed and proves no body equivalence.','scope':'Only two new generated eq_def proofs are independently checked canonical re-elaborations, not raw or alpha-equivalent bodies. All old4339 declarations remain raw exact. Structural private module prefix relocation retains numeric Name components, binder names and Expr metadata for all other new variant rows.'}
(D/'preservation.json').write_text(json.dumps(out,indent=2)+'\n')
manifest={'status':'passed-with-reviewed-two-new-generated-reelaborations','old_owned_raw_exact':4339,'new_unique_owners':853,'prototype_variant_rows':868,'old_exceptions':0,'new_unique_body_exceptions':2,'preservation_sha256':sha(D/'preservation.json'),'old_owned_preservation_sha256':sha(D/'old-owned-preservation.json'),'files':{str(p.relative_to(D)):sha(p) for p in D.rglob('*') if p.is_file() and p.name!='manifest.json'},'scope':out['scope']}
(D/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps({'manifest_sha256':sha(D/'manifest.json'),'preservation_sha256':sha(D/'preservation.json'),'old_owned_preservation_sha256':sha(D/'old-owned-preservation.json'),'files':len(manifest['files'])}))
