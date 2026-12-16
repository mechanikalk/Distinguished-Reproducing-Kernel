from pathlib import Path
import json,hashlib,gzip,collections,shutil
D=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for p in ['Concise-FrameCompletionExtension-result.json','Signatures-result.json','Audit-result.json','ExportPredecessor-result.json','ExportCanonical-result.json']:
 assert json.loads((D/p).read_text())['status']=='passed',p
oldns='Concise.FrameCompletionExtensionDraft';newns='Concise.FrameCompletionExtension'
with gzip.open(D/'predecessor-compiled-declarations.json.gz','rt') as f:pre_rows=json.load(f)
with gzip.open(D/'canonical-compiled-declarations.json.gz','rt') as f:can_rows=json.load(f)
assert len(pre_rows)==len(can_rows)==52
rows=pre_rows+can_rows;assert len(rows)==104
old={x['normalized_name']:x for x in rows if x['owner']==oldns};new={x['name']:x for x in rows if x['owner']==newns};assert len(old)==len(new)==52 and old.keys()==new.keys()
oldaxs={x['name'].replace(oldns,newns):x for x in json.loads((D/'predecessor-owned-axioms.json').read_text())};newaxs={x['name']:x for x in json.loads((D/'owned-axioms.json').read_text())};assert oldaxs.keys()==newaxs.keys()==old.keys()
checks=[]
for n in sorted(old):
 a,b=old[n],new[n];c={k:a[k]==b[k] for k in ['type','value','universes','kind']};c['axioms']=sorted(oldaxs[n]['axioms'])==sorted(newaxs[n]['axioms']);assert all(c.values()),(n,c)
 assert a['kind']==oldaxs[n]['kind']==newaxs[n]['kind']
 checks.append({'name':n,'predecessor_name':a['name'],'checks':c,'kind':b['kind'],'axioms':sorted(newaxs[n]['axioms']),
 'raw_type_exact_after_namespace':a['raw_type'].replace(oldns,newns)==b['raw_type'],
 'raw_body_exact_after_namespace':a['raw_value'].replace(oldns,newns)==b['raw_value']})
source=(D/'Concise/FrameCompletionExtension.lean').read_text();pre=(D/'Concise/FrameCompletionExtensionDraft.lean').read_text();assert pre.replace(oldns,newns)==source
routes=json.loads((D/'routes.json').read_text());assert len(routes)==7 and all(x['passed'] for x in routes)
specs=json.loads((D/'main-route-config.json').read_text());assert {s['root'] for s in specs}=={s['root'] for s in routes}
for spec in specs:
 r=next(r for r in routes if r['root']==spec['root']);assert set(spec['required'])=={p['target'] for p in r['required']};assert set(spec['forbidden'])==set(r['forbidden_absent']);assert spec['forbidden_prefixes']==r['forbidden_prefixes_absent']
normalization=['Replace exact Concise.FrameCompletionExtensionDraft namespace segment by Concise.FrameCompletionExtension, including private/generated names.','Erase Expr lam/forall/let binder names only; retain binder information, types, bodies, dependent-let flag and de Bruijn indices.','Erase Expr.mdata only; retain all other expression constructors, constants and universe levels.']
report={'status':'passed','source_transformation':'Exact namespace replacement only; all other source bytes unchanged.','normalization':normalization,'owned_count':52,'theorem_count':46,'source_header_count':24,
 'raw_type_exact_after_namespace_count':sum(r['raw_type_exact_after_namespace'] for r in checks),'raw_body_exact_after_namespace_count':sum(r['raw_body_exact_after_namespace'] for r in checks),
 'compiled_exports':json.loads((D/'raw-export-archives.json').read_text())['exports'],'canonical_source_sha256':sha(D/'Concise/FrameCompletionExtension.lean'),'predecessor_source_sha256':sha(D/'Concise/FrameCompletionExtensionDraft.lean'),'rows':checks}
report['export_method']='Separate environments for the two modules, each exact52owned. A combined import gives103 owners because both generate Concise.FrameCompletion.numberLine.eq_1; no ownership exception or omitted declaration is used in the independent comparison.'
report['shared_generated_name']='Concise.FrameCompletion.numberLine.eq_1'
report['shared_generated_name_complete_expression_checks']=next(r['checks'] for r in checks if r['name']==report['shared_generated_name'])
(D/'preservation.json').write_text(json.dumps(report,indent=2)+'\n')
contract={newns:{n:{'kind':newaxs[n]['kind'],'axioms':sorted(newaxs[n]['axioms'])} for n in sorted(newaxs)}}
(D/'owned-contract.json').write_text(json.dumps(contract,indent=2)+'\n')
print(json.dumps({'status':'passed','types_bodies_universes_kinds_axioms_preserved':52,'raw_type_exact':report['raw_type_exact_after_namespace_count'],'raw_body_exact':report['raw_body_exact_after_namespace_count'],'axiom_histogram':dict(collections.Counter(','.join(sorted(r['axioms'])) or '[]' for r in newaxs.values())),'preservation_sha256':sha(D/'preservation.json')}))
