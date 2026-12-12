from pathlib import Path
import hashlib,json,re
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
inputs=read(D/'inputs.json');run=read(D/'comparison-result.json');assert run['exit_code']==0 and run['inputs_sha256']==sha(D/'inputs.json') and run['bound_sources_artifacts_unchanged']
for p,h in inputs['files'].items():assert sha(R/p)==h,p
ax={r['name']:r for r in read(N/'canonical-audit/owned-axioms.json')['rows']};assert len(ax)==327
paths={'ideal':'ideal/owned-axioms.json','unique-core':'unique/core-audit/owned-axioms.json','unique-semantics':'unique/audit/owned-axioms.json','codecs':'codecs/owned-axioms.json','root':'root-module-audit/owned-axioms.json'}
rows=[]
for branch,path in paths.items():
 data=read(D/(branch+'-comparison.json'));result=read(D/(branch+'-result.json'));proto={r['name']:r for r in read(N/path)['rows']}
 assert data['status']=='passed' and result['exit_code']==0 and result['inputs_sha256']==sha(D/'inputs.json') and result['bound_sources_artifacts_unchanged']
 for raw in data['rows']:
  r=dict(raw,branch=branch);n=r['name'];old=proto[r['old_name']];new=ax[n]
  for f in ['raw_type_equal','private_rename_type_equal','private_rename_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch','passed']:assert r[f],(n,f)
  assert new['module']==r['canonical_owner'] and new['kind']==r['kind'] and new['module']=='Concise.'+old['module']
  assert sorted(old['builtin_axioms'])==sorted(new['builtin_axioms']) and old['equal'] and new['equal']
  r.update(prototype_axioms=sorted(old['builtin_axioms']),canonical_axioms=sorted(new['builtin_axioms']),axioms_equal=True,accepted_classification='raw-proof-exact' if r['raw_body_equal'] else 'exact-proof-modulo-structural-private-module-prefix-only')
  rows.append(r)
assert len(rows)==327 and {r['name'] for r in rows}==set(ax)
old=read(D/'old-main-comparison.json');oldrun=read(D/'old-main-result.json');assert old['status']=='passed' and oldrun['exit_code']==0 and old['variant_rows']==5192
fields=['raw_type_equal','raw_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch','passed'];assert all(all(r[f] for f in fields) for r in old['rows'])
base=read(R/'verification/native-datum-clauses-baseline/verification/concise-dependencies-raw.json');baseowned={r['name']:r for r in base if r['module']=='Concise' or r['module'].startswith('Concise.')};assert len(baseowned)==5192
combined=read(N/'canonical-audit/combined-owned-axiom-metadata.json');graphcheck=read(N/'canonical-audit/global-reference-comparison.json');assert graphcheck['status']=='passed' and graphcheck['old_local_graph_rows_exact']==11835 and not graphcheck['old_rows_changed'] and not graphcheck['old_rows_removed']
oldrows=[]
for r in old['rows']:
 b=baseowned[r['name']];c=combined[r['name']];assert b['axioms_audited'] and sorted(b['axioms'])==c['axioms'] and b['module']==r['canonical_owner'] and b['kind']==r['kind']
 oldrows.append(dict(r,axioms=c['axioms'],axiom_metadata_equal=True,axiom_source='frozen130-builtin; raw compiled expressions and all11835 old local reference rows unchanged; not a repeated builtin query'))
cohort=read(N/'canonical-source-cohort.json');srcrows=[]
for rec in cohort['new_source_records']:
 p=R/rec['prototype'];n=R/rec['source'];assert sha(p)==rec['prototype_sha256'] and sha(n)==rec['sha256']
 text=p.read_text()
 for module in cohort['new_modules']:text=re.sub(r'(?m)^import '+re.escape(module.removeprefix('Concise.'))+r'$', 'import '+module,text)
 assert text==n.read_text(),rec['module']
 srcrows.append({'module':rec['module'],'prototype_sha256':sha(p),'canonical_sha256':sha(n),'only_exact_import_prefixes_changed':True})
assert len(srcrows)==10
oldout={'status':'passed','old_owned_count':5192,'raw_statement_body_universe_kind_metadata_owner_exact':True,'old_axiom_metadata_exact':True,'old_local_graph_rows_exact':11835,'fresh_old_axiom_queries':0,'comparison_sha256':sha(D/'old-main-comparison.json'),'result_sha256':sha(D/'old-main-result.json'),'rows':oldrows}
(D/'old-owned-preservation.json').write_text(json.dumps(oldout,indent=2)+'\n')
out={'status':'passed-exact-prototype-to-canonical-preservation','old_owned_raw_exact':5192,'old_local_graph_rows_exact':11835,'old_axiom_metadata_retained':5192,'new_unique_owners':327,'prototype_variant_rows':327,'duplicate_public_generated_names':0,'new_unique_exact_bodies_mod_private_prefix':327,'new_unique_raw_bodies_equal_in_all_variants':sum(r['raw_body_equal'] for r in rows),'new_variant_rows_exact_mod_private_prefix':327,'new_generated_body_exception_names':[],'new_generated_body_exception_variant_rows':0,'all_prototype_types_universes_kinds_metadata_preserved':True,'all_prototype_axiom_sets_preserved':True,'all_canonical_owners_match_an_evidenced_prototype_owner':True,'all_canonical_owners_match_exact_prototype_module_relocation':True,'source_import_only_comparisons':srcrows,'rows':rows,'scope':'Every old5192 declaration remains raw exact, including owner and metadata. Every new327 declaration preserves statement/body/universes/kind/metadata with only structural private module prefix relocation where needed. No body re-elaboration, changed statement, duplicate variant or owner exception is accepted. Old builtin AX metadata is retained through exact preservation; fresh327 builtin/memo queries are separate.'}
(D/'preservation.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'old5192':'raw-exact','new327':'exact-mod-private-prefix','new_raw_bodies':out['new_unique_raw_bodies_equal_in_all_variants'],'exceptions':[],'preservation_sha256':sha(D/'preservation.json'),'old_owned_preservation_sha256':sha(D/'old-owned-preservation.json')}))
