from pathlib import Path
import collections, hashlib, json, re
P=Path(__file__).parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda n:json.loads((P/n).read_text())
write=lambda n,d:(P/n).write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
sources={'ScopeCompletenessDraft.lean':'073a0df3b0fca3179165065db81d6dc19ae944ee7311c4f63589f8b46ee49871','LegacyDomain.lean':'8ce4da45eee40c9cf6defde43fbb3c3792940a74600204c813ce969282f06f89'}
for n,h in sources.items():
 assert sha(P/n)==h,(n,'changed source')
 assert not re.search(r'\b(sorry|admit|axiom)\b', (P/n).read_text()),n
for n in ['ScopeCompletenessDraft','LegacyDomain','Audit','ReverseAudit','LegacyAudit','PublicBefore','PublicAfter','PublicSignatures']:
 assert read(n+'-result.json')['returncode']==0,n
for n in ['audit-summary.json','reverse-import/audit-summary.json','legacy-domain-audit.json']:
 assert read(n)['status']=='passed',n
rows=read('owned-axioms.json');rev=read('reverse-import/owned-axioms.json');legacy=read('legacy-domain-audit.json')
assert rows==rev,'import-order ownership/AX/closure mismatch'
assert len(rows)==93 and len(legacy['owned'])==3
assert all(not r['forbidden_hits'] for r in rows)
assert read('public-before-types.json')==read('public-after-types.json')
assert legacy['raw_original_type_equal'] and legacy['universe_params_equal']
boundary=read('type-boundary.json')
assert not boundary['new_endpoint_type_axioms']
assert set(boundary['old_endpoint_type_axioms'])=={'propext','Quot.sound','Classical.choice'}
assert set(boundary['supported_of_check_axioms'])=={'propext','Quot.sound'}
assert 'Nat.instTransOrd' in boundary['choice_path_avoiding_bounded_provider']
assert all(len(r['path'])>1 for r in read('routes.json'))
contract={'ScopeCompletenessDraft':{r['name']:{'kind':r['kind'],'axioms':sorted(r['axioms'])} for r in rows},'LegacyDomain':{r['name']:{'kind':r['kind'],'axioms':sorted(r['axioms'])} for r in legacy['owned']}}
write('owned-contract.json',contract)
write('public-preservation.json',{'status':'passed','public_count':18,'all_types_universe_parameters_equal':True,'normalization':'Binder names replaced by anonymous; Expr metadata removed. All remaining Expr constructors, constants, levels, binder info and universe parameters unchanged. No body identity claimed.','predecessor_sha256':sha(P/'pre-stable-equations/ScopeCompletenessDraft.lean'),'successor_sha256':sources['ScopeCompletenessDraft.lean'],'names':read('public-names.json')})
write('mixed-import-comparison.json',{'status':'passed','owned_count':93,'both_import_orders_builtin_memo_equal':True,'names_kinds_axioms_dependency_counts_and_forbidden_hits_exactly_equal':True,'type_boundary_exactly_equal':read('type-boundary.json')==read('reverse-import/type-boundary.json'),'primary_imports':['ScopeCompletenessDraft','Concise.ConstructiveScopeBridge'],'reverse_imports':['Concise.ConstructiveScopeBridge','ScopeCompletenessDraft']})
base=read('peer-reviews.json')
for r in base:assert sha(P/r['path'])==r['sha256']
scope=Path('/private/tmp/CH2ScopeIntegration')
assert sha(scope/'manifest.json')=='79a0581a49b64e88fd19c7a279e4396b4933b9c656b44cf643e4d73bc9aaba8a'
inputs=json.loads((scope/'inputs.json').read_text())
inputs['canonical_scope_manifest']={'path':str(scope/'manifest.json'),'sha256':sha(scope/'manifest.json')}
inputs['canonical_scope_artifacts']={n:sha(scope/n) for n in ['Concise/ConstructiveScope.olean','Concise/ConstructiveScopeBridge.olean']}
inputs['scope_inputs_note']='The current private Concise prefix resolves only immutable physical baseline/current-child and frozen canonical-scope artifacts. Unchanged Drk/Mathlib cache is read-only.'
write('dependency-inputs.json',inputs)
forbidden=['Drk.Logicality.NativeArithmetic.'+n for n in ['termRegisters','formulaRegisters','TraceSupported','traceSupported','traceSupported_complete','traceSupported_derivation','inferTraceProof','checkTraceProofCode','decodeNFormula']]+['Concise.ConstructiveCompleteness.traceSupported_complete','Concise.ConstructiveCompleteness.traceSupported_derivation','sorryAx']
write('route-config.json',{'direct_root':'Concise.ConstructiveScope.complete','required':[r['target'] for r in read('routes.json')],'forbidden':forbidden,'forbidden_prefixes':['Finset.'],'forbidden_exact_additional':['Finset'],'forbidden_name_fragments':['.Finset.'],'forbidden_owning_modules':['Concise.ConstructiveScopeBridge'],'coverage':'Every declaration owned by ScopeCompletenessDraft, full type and body transitive closure, not merely the direct public root; builtin collector equals memo for every owner in both import orders.','new_endpoint_type_axioms':[],'own_helper_choice_exclusion_except':['Concise.ConstructiveScope.complete','Concise.ConstructiveScope.derivation'],'retained_provider':'Drk.Logicality.NativeArithmetic.number_boundedAt','legacy_root':'Concise.ScopeCompletenessLegacyDraft.complete_with_legacy_inputs','legacy_required':['Concise.ConstructiveScope.complete','Concise.ConstructiveScope.formulaClosed_legacy','Concise.ConstructiveScope.traceSupported_legacy'],'legacy_forbidden_completeness':forbidden[4:6]+forbidden[9:11]})
evidence=[]
# Preserve reproducible source, private artifacts, final reports, and failed/prior
# checkpoints. Exclude dependency symlinks/copies, transient probes and manifest.
selected=[n for n in P.iterdir() if n.is_file() and not n.is_symlink() and n.name not in ['manifest.json','support-choice-path.json'] and (n.suffix in ['.lean','.json','.log','.md','.py'] or n.name in ['LEAN_PATH','BASELINE_LEAN_PATH','ScopeCompletenessDraft.olean','LegacyDomain.olean']) and not n.name.startswith(('EquationProbe','SupportProbe','SupportPath'))]
selected += [x for d in ['reviews','reverse-import','failed-bridge-import-audit','pre-stable-equations','before-structural-recursion'] for x in (P/d).rglob('*') if x.is_file() and not x.is_symlink() and x.suffix in ['.lean','.json','.log']]
for f in sorted(set(selected)):
 evidence.append({'path':str(f.relative_to(P)),'sha256':sha(f),'bytes':f.stat().st_size})
dist=collections.Counter(','.join(sorted(r['axioms'])) or '[]' for r in rows)
manifest={'status':'passed-private-future-only','sources':sources,'artifacts':{n:sha(P/n) for n in ['ScopeCompletenessDraft.olean','LegacyDomain.olean']},'direct_owned_count':93,'direct_theorem_constants':sum(r['kind']=='theorem' for r in rows),'direct_axiom_distribution':dict(dist),'legacy_owned_count':3,'legacy_axioms':['Classical.choice','Quot.sound','propext'],'source_signatures':21,'public_axiom_reports':19,'direct_required_routes':8,'both_import_orders_full_owned_audit':'passed','exact_original_public_completeness_type_and_universes':'passed','public_type_preservation':{'count':18,'normalization':'binder names and Expr metadata only; no body identity claim'},'scope':'Exact original closed recognized fragment with unchanged truth/valuation inputs, all seven cases and unrestricted supported bounded rows including unbounded existentials. No full-language completeness or proof-search claim.','foundations':'Direct complete TYPE has [], full theorem retains standard3. Finset type-origin dependencies removed; bounded semantic DNE and separate Nat.instTransOrd implementation Choice paths remain. Lean/Nat and imports remain.','canonical_cohort':'No canonical source/cache/checker/ledger edits; frozen 106-source cohort unaffected. Future-only.','failed_predecessor_scope':'failed-bridge-import-audit is intentionally failed original mixed-import evidence; pre-stable-equations is passed direct-only predecessor; before-structural-recursion is passed mixed-import predecessor with an additional incidental helper Choice path. None is the current source or current claim.','suggested_preservation_destination':'verification/next-constructive-scope-completeness-checkpoint','peer_reviews':base,'files':evidence}
write('manifest.json',manifest)
print('FROZEN',P/'manifest.json',sha(P/'manifest.json'))
print('evidence files',len(evidence),'bytes',sum(r['bytes'] for r in evidence))
