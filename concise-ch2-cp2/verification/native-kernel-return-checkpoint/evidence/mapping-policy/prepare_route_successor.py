"""Seal the bounded approved context successor on the corrected15-source graph."""
from pathlib import Path
from collections import deque
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Y=R/'verification/work-native-kernel-return';D=Path(__file__).resolve().parent;A=Y/'audit';OLD=A/'attempt-2-generated-injectivity-axiom'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
proposal=read(D/'membership-route-proposal.json');prior=read(D/'membership-route-proposal-preflight.json');cohort_path=Y/'prototype-source-cohort-v2.json';cohort=read(cohort_path)
assert sha(cohort_path)!=proposal['prototype_source_cohort_sha256'] and cohort['module_count']==len(cohort['modules'])==15
for row in cohort['modules']:assert sha(R/row['source'])==row['source_sha256'] and sha(R/row['artifact'])==row['artifact_sha256']
raw=read(A/'full-graph.json');rows={r['name']:r for r in raw};assert len(rows)==len(raw)
hist={r['name'] for r in read(A/'historical-supplier-inventory.json')};oldhist={r['name'] for r in read(OLD/'historical-supplier-inventory.json')};assert hist==oldhist and len(hist)==233
assert sha(OLD/'full-graph.json')==prior['graph_sha256']
cache={}
def closure(root):
 if root in cache:return cache[root]
 seen=set();todo=[root]
 while todo:
  n=todo.pop()
  if n in seen:continue
  assert n in rows,n;seen.add(n);todo+=rows[n]['dependencies']
 cache[root]=seen;return seen

def paths_to(root,targets):
 todo=deque([root]);parents={root:None};remaining=set(targets);out={}
 while todo and remaining:
  n=todo.popleft()
  if n in remaining:
   path=[];cursor=n
   while cursor is not None:path.append(cursor);cursor=parents[cursor]
   path.reverse();edges=[]
   for x,y in zip(path,path[1:]):
    kinds=[key for key,field in [('TYPE','type_references'),('BODY','body_references')] if y in rows[x][field]]
    edges.append({'from':x,'to':y,'edge_kinds':kinds or ['inductive-constructor']})
   out[n]={'path':path,'edges':edges};remaining.remove(n)
  for c in rows[n]['dependencies']:
   if c not in parents:parents[c]=n;todo.append(c)
 assert not remaining
 return out
outrows={};measured={};corrected=[]
for root,original in proposal['routes'].items():
 reach=closure(root);expected=set(prior['routes'][root]['historical_hits']);hits=reach&hist
 assert hits==expected,root
 assert set(original['required'])<=reach and set(original['direct_body'])<=set(rows[root]['body_references']),root
 assert not set(original['forbidden'])&reach and not any(any(n.startswith(p) for p in original['forbidden_prefixes']) for n in reach),root
 strict=original['source_context_class']=='strict-entailment-or-stored-syntax'
 if strict and expected-{'Drk.FPL.CarriedAnchorFrame.companion._proof_1'}:
  assert prior['routes'][root]['unexpected_strict_historical_hits'];corrected.append(root)
  scalar='Drk.FPL.KernelJetCarrier.overlap_zero_right' in expected
  basis='Drk.FPL.IntrinsicPhaseSuccessor.gluedProposal._proof_1' in expected
  assert scalar or basis
  kind='inherited-scalar-section-and-reproductive-basis-support' if scalar and basis else ('inherited-scalar-section-support' if scalar else 'inherited-reproductive-basis-support')
 elif expected:kind='inherited-datum-admission-history' if not strict else 'inherited-numeric-index-helper'
 else:kind=None
 config={k:original[k] for k in ['group','required','direct_body','forbidden_prefixes','fixed_certificate_independence']}
 config.update(forbidden=sorted(set(original['forbidden'])|hist|{'sorryAx'}),diagnostic_expected_present=sorted(expected),diagnostic_kind=kind,diagnostic_only=bool(expected),scope=original['source_context_class'])
 assert set(config['forbidden'])&reach==expected
 if config['fixed_certificate_independence']:assert not set(proposal['fixed_suppliers'])&reach and set(proposal['fixed_suppliers'])<=set(config['forbidden'])
 outrows[root]=config;measured[root]={'closure_count':len(reach),'historical_context_paths':paths_to(root,expected),'fixed_certificate_independence':config['fixed_certificate_independence']}
assert len(corrected)==11 and len(outrows)==28 and not outrows['Concise.NativeEqualityProblemMembership.accepted_sound']['diagnostic_expected_present']
assert set(outrows['Concise.NativeFrameKernelMembership.kernel_at_source']['diagnostic_expected_present'])==set(prior['routes']['Concise.NativeFrameKernelMembership.kernel_at_source']['historical_hits'])
record={'status':'graph-validated-membership-route-contract','ready_for_route_audit':True,'ready_for_main_integration':False,'prototype_source_cohort':{'path':str(cohort_path.relative_to(R)),'sha256':sha(cohort_path)},'graph_sha256':sha(A/'full-graph.json'),'historical_supplier_inventory_sha256':sha(A/'historical-supplier-inventory.json'),'historical_supplier_count':len(hist),'source_proposal_sha256':sha(D/'membership-route-proposal.json'),'failed_stronger_proposal_sha256':sha(D/'membership-route-proposal-preflight.json'),'path_diagnostic_sha256':sha(D/'membership-inherited-context-paths.json'),'route_count':len(outrows),'routes':outrows,'measured_routes':measured,'fixed_suppliers':proposal['fixed_suppliers'],'bounded_context_successor_roots':sorted(corrected),'unchanged_required_and_direct_sets':True,'removed_fixed_exclusions':[],'root_authorized_scope':'Exact measured scalar/basis context diagnostics for the11 previously overstrict roots, with TYPE/BODY paths. No full independence from oldgeometry claimed. Generic accepted_sound stays clean; substantive old frame/unitarity/kernel-return conclusions and all fixed providers remain forbidden on arbitrary-code entailments. Other original admission/history wrappers remain explicitly contextual.','audit_terminal_axioms_required':True,'main_files_written':False,'original_files_written':False}
p=D/'membership-route-contract.json';assert not p.exists();p.write_text(json.dumps(record,indent=2)+'\n');print(sha(p))
