from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
run=read(D/'Audit-result.json');assert run['returncode']==0 and run['bound_sources_artifacts_unchanged'] and run['inputs_sha256']==sha(D/'inputs.json')
R=D.parents[3]
for p,h in read(D/'inputs.json')['files'].items():assert sha(R/p)==h
raw=read(D/'full-graph.json');by={r['name']:r for r in raw};assert len(raw)==len(by)==22606
assert not any(r['kind']=='missing' for r in raw)
ax=read(D/'owned-axioms.json');expected={'Concise.KernelNondegeneracy.'+n for n in ['signed_separating_left','signed_nondegenerate','kernel_nondegenerate','kernel_gram_det_nonzero']}
assert ax['status']=='passed' and ax['owned_count']==4 and {r['name'] for r in ax['rows']}==expected
for r in ax['rows']:assert r['kind']=='theorem' and r['equal'] and sorted(r['builtin_axioms'])==sorted(r['memoized_axioms'])==['Classical.choice','Quot.sound','propext']
def closure(root):
 seen=set();todo=[root]
 while todo:
  n=todo.pop()
  if n in seen:continue
  assert n in by,n;seen.add(n);todo.extend(by[n]['dependencies'])
 return seen
checks=read(D/'audit-name-checks.json');forbidden=set(checks['exclusions'])
prefixes=['Concise.QuadranceSpread.','Concise.TraceProjectors.']
required={
 'signed_separating_left':{'Concise.GenericTraceProjectors.signedForm'},
 'signed_nondegenerate':{'Concise.KernelNondegeneracy.signed_separating_left','Concise.GenericTraceProjectors.signedForm_hermitian'},
 'kernel_nondegenerate':{'Concise.PhaseRecovery.kernel_zero_iff','Concise.KernelNondegeneracy.signed_nondegenerate'},
 'kernel_gram_det_nonzero':{'Concise.KernelNondegeneracy.kernel_nondegenerate','Concise.ArbitraryHermitianGeometry.gram_det_nonzero'}}
results=[]
for root in sorted(expected):
 reached=closure(root);req=required[root.rsplit('.',1)[1]]
 assert req<=set(by[root]['body_references']),(root,req-set(by[root]['body_references']))
 hits=forbidden&reached;prefixhits={n for n in reached if any(n.startswith(p) for p in prefixes)}
 assert not hits and not prefixhits,(root,hits,prefixhits)
 results.append({'root':root,'required':sorted(req),'direct_body_required':sorted(req),'forbidden':sorted(forbidden),'forbidden_prefixes':prefixes,'full_imported_closure_count':len(reached),'forbidden_found':[],'scope':'Full TYPE/BODY closure, including inductive constructor expansion; inherited imported scalar/topological structures remain allowed.'})
result={'status':'passed','owned_count':4,'full_graph_nodes':len(raw),'routes':results,'fresh_builtin_memo_axiom_equality':True,'source_sha256':sha(D.parent/'KernelNondegeneracy.lean'),'audit_result_sha256':sha(D/'Audit-result.json'),'full_graph_sha256':sha(D/'full-graph.json'),'owned_axioms_sha256':sha(D/'owned-axioms.json'),'scope':'Future-only kernel nondegeneracy and Gram invertibility derivations. All four roots precede projection/quadrance/spread and exclude fixed coefficient certificates and old Hermitian-pairing uniqueness. No imported-foundation elimination claim.','main_files_written':False}
p=D/'routes.json';assert not p.exists();p.write_text(json.dumps(result,indent=2)+'\n');print(sha(p))
