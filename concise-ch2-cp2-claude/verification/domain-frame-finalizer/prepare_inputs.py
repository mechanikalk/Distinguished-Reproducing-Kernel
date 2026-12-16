from pathlib import Path
import json,hashlib
D=Path(__file__).resolve().parent;Q=D.parent;R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');V=R/'verification';B=Path('/private/tmp/CH2DomainFrameBaseline')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
a=read(Q/'application-result.json');b=read(B/'manifest.json');old=read(Path('/private/tmp/CH2StructuralMembershipRoot/finalize/checkpoint-inputs.json'))
assert len(a['source_sha256'])==102
oldman={p.name:{'path':str(p.relative_to(R)),'sha256':sha(p)} for p in sorted((V/'pre-domain-frame-integration-manifests').glob('integration-*.json'))};assert len(oldman)==30
new={}
for name,folder,fields in [
 ('integration-empty-completeness-children.json','empty-completeness-children-checkpoint', [('source','sha256'),('validation','owned_declarations'),('validation','owned_theorems'),('validation','raw_old_types_universes_kinds_preserved'),('validation','raw_other_bodies_preserved'),('validation','raw_changed_bodies'),('validation','axiom_histogram'),('replacement','all_other_source_bytes_exact')]),
 ('integration-frame-completion.json','frame-completion-checkpoint',[('source_sha256',),('owned_declarations',),('owned_theorems',),('full_required_forbidden_routes',),('preservation','all_22_types_bodies_universes_kinds_axiom_sets')]),
 ('integration-kernel-modulus.json','kernel-modulus-checkpoint',[('canonical_source_sha256',),('owned_declarations',),('owned_theorems',),('all_owned_types_bodies_universes_preserved',),('owned_by_module',),('required_forbidden_routes',)])]:
 p=V/name;f=V/folder/'manifest.json';assert sha(p)==sha(f)
 m=read(p);checks=[]
 for keys in fields:
  value=m
  for k in keys:value=value[k]
  checks.append({'keys':list(keys),'value':value})
 new[name]={'path':str(p.relative_to(R)),'frozen_path':str(f.relative_to(R)),'sha256':sha(p),'field_checks':checks}
contracts={};contractfiles={}
for rel in ['empty-completeness-children-checkpoint/owned-contract.json','frame-completion-checkpoint/owned-contract.json','kernel-modulus-checkpoint/owned-contract.json']:
 p=V/rel;contracts.update(read(p));contractfiles[str(p.relative_to(R))]=sha(p)
for module in ['Concise.SolutionMembership','Concise.RadialLogReadouts']:
 spec=old['new_owned_evidence'][module];p=R/spec['path'];assert sha(p)==spec['sha256']
 contracts[module]={r['name']:{'kind':r['kind'],'axioms':sorted(r['axioms'])} for r in read(p)};contractfiles[spec['path']]=sha(p)
routes=[]
for p in [V/'frame-completion-checkpoint/main-route-config.json',V/'kernel-modulus-checkpoint/main-route-config.json']:routes+=read(p)
relocations={str(p.relative_to(R)):sha(p) for p in sorted(V.rglob('relocation.json'))}
# Every older explicitly reviewed relocation remains included, with its original hash.
for p,h in old['immutable_relocations'].items():assert relocations[p]==h
stages=read(V/'staged-drafts.json');pending={e['path']:e['intended_successor'] for e in stages if 'integrated_successor' not in e};assert len(stages)==80 and len(pending)==4
pre=read(B/'verification/concise-audit.json')
docs=['README.md','docs/foundations-audit.md','docs/concise-obligations.md','docs/compact-dual-source-ledger.md','docs/next-algebraic-mappings.md']
pins={'format':3,'ready':True,'application_result_sha256':sha(Q/'application-result.json'),'baseline_manifest_sha256':sha(B/'manifest.json'),'baseline_main_report_sha256':b['main_report_sha256'],'baseline_source_sha256':b['source_sha256'],'checker_sha256':a['checker_sha256'],'source_pins':a['source_sha256'],'documentation_sha256':{p:sha(R/p) for p in docs},'pre_finalization_stages_sha256':sha(V/'staged-drafts.json'),'old_manifests':oldman,'new_manifests':new,'owned_contracts':contracts,'owned_contract_evidence_sha256':contractfiles,'immutable_relocations':relocations,'structural_audit_key':'structural_solution_audit','structural_route_roots':old['structural_route_roots'],'domain_frame_routes':routes,'pending_stages':pending,'source_checker_sha256':sha(R/'scripts/check_source_ledger.py'),'baseline_report_counts':{'public_theorems':pre['theorem_count'],'owned_declarations':pre['owned_declaration_audit']['declaration_count'],'owned_theorems':pre['owned_declaration_audit']['theorem_count'],'imports':pre['import_report']['module_count'],'reachable_theorems':pre['dependency_summary']['reachable_local_theorems'],'reachable_modules':pre['dependency_summary']['reachable_local_modules']}}
(D/'checkpoint-inputs.json').write_text(json.dumps(pins,indent=2)+'\n');print('pins',sha(D/'checkpoint-inputs.json'),'relocations',len(relocations),'contracts',{k:len(v) for k,v in contracts.items()})
