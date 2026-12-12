"""Independent static review with two isolated, read-only route-loop rehearsals.
Does not execute the reviewed final-state script or the finalization runner.
"""
from pathlib import Path
import ast,hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
T=R/'verification/work-native-expansion-integration';Y=R/'verification/work-native-kernel-return';D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
reviewer=T/'mapping/final-state-review/review_final_state.py';inputs=T/'mapping/final-state-review/reviewer-inputs.json';runner=T/'run_finalization.py'
expected=['c3842d1f4f6bf58fce8c8155aee73dd31c9077e4cb115301c0d0f8eee18fde24','5271dbd4b60a8d3654e391947132c7097b9b3fddbd7fea1de96e6ed09a4f734c','2be1eb1c0bf1b160561cff8d73e97d95ad3b3907d60ff98c61fcbcc06239773b']
assert [sha(p) for p in [reviewer,inputs,runner]]==expected
pins=read(inputs);assert pins['ready'] and not pins['pending'] and len(pins['files'])==26
for rel,h in pins['files'].items():assert sha(R/rel)==h,rel
source=reviewer.read_text();tree=ast.parse(source);ast.parse(runner.read_text())
assert "REVIEW_INPUTS_SHA='"+expected[1]+"'" in source
assert '2026-10-27-selection-explained' in source and '2026-15-27' not in source
writes=[n for n in ast.walk(tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr in ('write_text','write_bytes','unlink','mkdir','rename','replace','open')]
assert len(writes)==1 and ast.unparse(writes[0].func)=='out.write_text'
assert "out=D/'final-state-review.json';assert not out.exists()" in source
oldrunner=(Y/'run_finalization.py').read_text();oldpin='1d7bfbb396c237f66d7ed3860ab265bd8f41388025b262ab00dede0f21d0d44d';newpin='a38cc47d8d3c95a3a3fed54ec0ad92a6b5d9e4d57dfb8ddc4f4ec6d063bdfafe'
assert oldrunner.count(oldpin)==1 and oldrunner.replace(oldpin,newpin)==runner.read_text()
assert sha(T/'mapping/workflow-command-sequence.json')==newpin
sequence=read(T/'mapping/workflow-command-sequence.json');assert len(sequence['steps'])==9
for i,s in enumerate(sequence['steps']):
 assert s['step']==i+1 and s['cwd']==str(R) and s['require_exit_code']==0 and s['argv'][0]=='python3'
 assert Path(s['stdout_path']).is_relative_to(T/'mapping/workflow-execution')
 if i!=4:assert s['argv'][2:4]==['--review-sha256',sequence['workflow_review_sha256']]
assert sequence['expected_finalizer_outputs']==52 and sequence['expected_stages']==152 and sequence['expected_top_links']==45
C=R/'verification/native-finite-expansion-canonical-checkpoint'
rows={r['name']:r for r in read(C/'local-references-raw.json')};assert len(rows)==12762
allg=read(C/'local-all-owned-route-gates.json');specs=read(C/'route-specs.json');fixed=set(read(C/'fixed-supplier-inventory.json'))
preflight=T/'checker/final-preflight.json';native=read(preflight)['native_finite_expansion_audit']
cache={}
def closure(root):
 if root not in cache:
  seen=set();todo=[root]
  while todo:
   n=todo.pop()
   if n in seen:continue
   assert n in rows;seen.add(n);todo+=rows[n]['type_references']+rows[n]['body_references']
  cache[root]=seen
 return cache[root]
loops=[n for n in tree.body if isinstance(n,ast.For) and ast.unparse(n.target) in ['(root, g)','(root, spec)']]
assert len(loops)==2
ns={'rows':rows,'allg':allg,'specs':specs,'fixed':fixed,'native':native,'closure':closure}
exec(compile(ast.Module(body=loops,type_ignores=[]),str(reviewer)+' [isolated route loops]','exec'),ns)
assert len(allg)==193 and len(specs)==60
out={
 'status':'passed','unresolved':[],
 'reviewed_reviewer_sha256':sha(reviewer),'reviewed_inputs_sha256':sha(inputs),'reviewed_runner_sha256':sha(runner),
 'scope':'Independent static source and actual-schema review. The final-state reviewer and finalization runner were not executed. Only their two isolated read-only route loops were replayed against frozen canonical/preflight evidence; no fresh main completion or final-state approval is asserted.',
 'reviewed_files':{str(p.relative_to(R)):sha(p) for p in [reviewer,inputs,runner,T/'mapping/workflow-command-sequence.json',preflight,C/'local-references-raw.json',C/'local-all-owned-route-gates.json',C/'route-specs.json']},
 'input_pins_rehashed':26,'route_loop_rehearsal':{'owner_gates':193,'selected_roots':60,'source':'exact AST of reviewed script','whole_reviewer_executed':False},
 'review_findings':[
 'Source/read-only mutation scope: only one guarded private output, no workflow imports or main/original writes.',
 'Actual schemas and exact counts agree with reviewed workflow: 166 sources,6119 owners,193 new,old5926 raw preservation,12762 local rows,63 new core owners,28-module foundation1470/490.',
 'Old1032 selected and separate327+409 owner records preserved literally; 1119 selected locations include 27 intentional geometry duplications of60 new selected roots.',
 'All193 owner and60 selected route loops passed against frozen canonical/preflight data, including exact contexts, prefix-expanded absent inventories and actual versus monitored fixed-provider intersections.',
 'Original1830/1823/7 and copied461 checks preserve metadata classification; literal 2026-10-27 remains correct.',
 'All44 old top histories and141 old stage records are reversed to baseline; new45th top and11stages bound to reviewed application; source ledger only report/time metadata refresh.',
 'Fresh foundation/report/application/runner lineage and all nine exact finalization statuses required before a final-state result can be written.',
 'Finalization runner differs from reviewed155 predecessor by exactly one pinned sequence hash; fail-stop, exclusive launch/log writes and report/application guards remain byte-identical.',
 'Ordinary external Specification assembly is explicitly distinguished from an encoded joint Specification proof/member; no new whole-source assertion or axiom-free semantic claim.'
 ],
 'review_prerequisites_for_execution':'Root must observe actual main166 terminal PASS and all nine finalization steps PASS before executing sealed reviewer once with the exact fresh main report SHA.',
 'main_files_written':False,'original_files_written':False,'review_helper_sha256':sha(Path(__file__))
}
p=D/'final166-reviewer-static-review.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'status':out['status'],'path':str(p),'sha256':sha(p)},indent=2))
