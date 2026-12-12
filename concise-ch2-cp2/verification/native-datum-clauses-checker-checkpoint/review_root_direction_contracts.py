"""Read-only replay of the five prototype modules' direction contracts."""
from pathlib import Path
import hashlib,json,collections
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1];A=N/'root-module-audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_source_artifact_files_unchanged'] and run['main130_sources_unchanged']
assert '-DwarningAsError=true' in run['command'] and run['inputs_sha256']==sha(A/'inputs.json')
inputs=read(A/'inputs.json')['files']
for path,h in inputs.items():assert sha(R/path)==h,path
rows=read(A/'owned-axioms.json')['rows'];owned=read(A/'owned-contract.json');g={r['name']:r for r in read(A/'full-graph.json')};gates=read(A/'all-owned-route-gates.json');specs=read(A/'route-specs.json');result=read(A/'routes.json')
assert result['status']=='passed' and len(rows)==len(owned)==len(gates)==106 and len(specs)==46
assert result['graph_sha256']==sha(A/'full-graph.json') and result['axioms_sha256']==sha(A/'owned-axioms.json')
assert result['route_specs_sha256']==sha(A/'route-specs.json') and result['all_owned_gate_sha256']==sha(A/'all-owned-route-gates.json')
for row in rows:
 assert row['equal'] and sorted(row['builtin_axioms'])==sorted(row['memoized_axioms'])
 assert owned[row['name']]=={k:row[k] for k in ['module','kind']}|{'axioms':sorted(row['builtin_axioms'])}
old=set(read(A/'old-frame-theorems.json'));baseline=read(R/'verification/native-datum-clauses-baseline/verification/concise-dependencies-raw.json')
assert old=={r['name'] for r in baseline if r['module']=='Drk.Papers.NoFreeParameters.CarriedAnchorFrame' and r['kind']=='theorem'} and len(old)==16
helper='Drk.FPL.CarriedAnchorFrame.companion._proof_1';old13=old-{'Drk.FPL.CarriedAnchorFrame.companion.eq_1','Drk.FPL.CarriedAnchorFrame.frame.eq_1','_private.Drk.Papers.NoFreeParameters.CarriedAnchorFrame.0.Drk.FPL.CarriedAnchorFrame.quarter.eq_1'}
assert len(old13)==13
fixed={'Concise.NativeCompanionCore.certificate','Concise.NativeCompanionCore.accepted','Concise.NativeCompanionMembership.code','Concise.NativeCompanionMembership.code_accepted'}
cache={}
def closure(root):
 if root not in cache:
  reached=set();todo=[root]
  while todo:
   name=todo.pop()
   if name in reached:continue
   assert name in g,name
   reached.add(name);todo.extend(g[name]['dependencies'])
  cache[root]=reached
 return cache[root]
def forbidden(spec):return set(spec['forbidden'])|{n for n in g if any(n.startswith(p) for p in spec['forbidden_prefixes'])}
owner_diag=collections.Counter()
for name,spec in gates.items():
 assert old<=set(spec['forbidden'])
 expected=set(spec['diagnostic_expected_present']);assert expected in [set(),{helper},old13]
 assert forbidden(spec)&closure(name)==expected,name
 if spec['fixed_certificate_independence']:assert fixed<=set(spec['forbidden']) and not fixed&closure(name)
 owner_diag[len(expected)]+=1
assert owner_diag=={0:87,1:9,13:10}
recorded={r['root']:r for r in result['routes']};counts=collections.Counter();edges=0
for name,spec in specs.items():
 reached=closure(name);expected=set(spec['diagnostic_expected_present']);actual=recorded[name]
 assert old<=set(spec['forbidden']) and forbidden(spec)&reached==expected
 assert set(spec['required'])|set(spec['external_required'])<=reached
 assert set(spec['direct_body'])<=set(g[name]['body_references'])
 assert bool(expected)==spec['diagnostic_only']
 assert actual['passed'] and set(actual['diagnostic_present'])==expected
 assert set(actual['diagnostic_paths'])==expected
 for target,path in actual['diagnostic_paths'].items():
  current=name
  for edge in path:
   assert edge['from']==current and edge['edge'] in ['type','body']
   assert edge['to'] in g[current][edge['edge']+'_references'];current=edge['to'];edges+=1
  assert current==target
 if expected=={helper}:assert spec['diagnostic_kind']=='inherited-numeric-index-helper'
 if expected==old13:assert spec['diagnostic_kind']=='inherited-datum-existence-history'
 counts[len(expected)]+=1
assert counts=={0:29,1:7,13:10}
for name in ['Concise.NativeUniquePairMembership.accepted_sound','Concise.NativeCompanionMeaning.full_of_accepted']:
 assert not (old|fixed)&closure(name)
for name in ['Concise.NativeUniquePairMembership.member_sound','Concise.NativeCompanionMembership.full_statement_of_member']:
 assert old&closure(name)=={helper} and not fixed&closure(name)
inspect=N/'reviews/frame-helper-inspection-result.json';ir=read(inspect);assert ir['returncode']==0 and ir['bound_inputs_unchanged']
assert ir['inputs_sha256']==sha(N/'reviews/frame-helper-inspection-inputs.json')
log=(N/'reviews/frame-helper-inspection.log').read_text();assert 'NeZero (1 + 1)' in log and 'Nat.instNeZeroSucc' in log
files=[A/p for p in ['Audit-result.json','inputs.json','owned-axioms.json','owned-contract.json','full-graph.json','all-owned-route-gates.json','route-specs.json','routes.json','old-frame-theorems.json','prepare_routes.py']]
files += [N/'reviews'/p for p in ['frame-helper-inspection-result.json','frame-helper-inspection-inputs.json','frame-helper-inspection.log']]
review={'status':'passed','unresolved':[],'reviewed_files':{str(p.relative_to(N)):sha(p) for p in files},'fresh_owned_rows_reviewed':106,'selected_routes_replayed':46,'ordinary_routes':29,'numeric_helper_diagnostics':7,'datum_context_diagnostics':10,'all_owned_intersections':dict(owner_diag),'diagnostic_path_edges_checked':edges,'generic_acceptance_old_frame_and_fixed_suppliers_absent':True,'member_direction_old_frame_hit_exactly_numeric_helper':True,'numeric_helper_statement':'NeZero (1 + 1) := Nat.instNeZeroSucc','scope':'Independent read-only source-informed contract and full-graph evidence review. All16 old-frame theorem exclusions retained; exact inherited hits are diagnostics. Prototype evidence, not final canonical140 approval or a repeated Lean/AX audit.','policy_findings':['Every root and every106 owner keeps all16 old-frame theorems in its monitored forbidden set; context exceptions are explicit expected intersections, not removed exclusions.','Generic raw-code accepted_sound reaches decodeProblem/decodeCertificate and generic UniquePair soundness; full_of_accepted reaches generic soundness and the full statement interpretation, without distinguished target acceptance.','The seven selected numeric-helper diagnostics are member-typed directions whose only old-frame theorem is the printed numeral instance; their actual old mathematical laws and fixed-target acceptance remain absent.','The ten existence/history diagnostics retain exactly13 old theorem hits. They prove the target statement through new checker routes while retaining original datum existence/reproduction dependencies.','Native scalar-section uniqueness interpretation requires both scalar-pair read/write inverse routes and all parameter quantifiers; no numeral-only or readout-only acceptance proxy appears.'],'limitations':['This checkpoint does not eliminate old companion laws from original source admission, existence or history.','New semantic proofs retain complex-field/Lean foundations.','Canonical source/ownership/raw-body evidence and fresh327 queries remain separate required inputs.']}
(D/'root-direction-contract-review.json').write_text(json.dumps(review,indent=2)+'\n');print(sha(D/'root-direction-contract-review.json'))
