"""Independent source-derived selected-route requirements; never edits proof or main files."""
from pathlib import Path
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Z=R/'verification/work-native-finite-expansions'; A=Z/'audit'; D=Path(__file__).parent
W=R/'verification/work-native-specification-assembly'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
graph={r['name']:r for r in read(A/'full-graph.json')}
P={x:'Concise.Native'+y for x,y in {
 'I':'FiniteSumInterpretation','S':'FiniteSumSemantics','C':'FiniteSumCore',
 'B':'FiniteSumCodecs','M':'FiniteSumMembership','E':'ExpansionMeaning',
 'T':'ExpansionMembership','A':'SpecificationAssembly','P':'GeometryPacket',
 'G':'GeometryInterpretation','U':'UniquePairInterpretation','J':'ExpansionCore',
 'H':'CompanionMeaning'}.items()}
def full(s):
 a,sep,b=s.partition('.')
 return P[a]+'.'+b if a in P and sep else s
def closure(n):
 seen=set();todo=[n]
 while todo:
  a=todo.pop()
  if a in seen:continue
  seen.add(a);todo.extend(graph.get(a,{}).get('dependencies',[]))
 return seen
routes={}
def route(n,group,req,ctx='clean',extra=()):
 n=full(n); req=[full(x) for x in req.split()]
 routes[n]={'group':group,'required':sorted(set(req+[full(x) for x in extra])),
  'direct_body':sorted(req),'historical_context_policy':ctx,
  'fixed_certificate_independence':True}
# Each requirement follows the named source proof, not a theorem-name classifier.
route('I.scalarValues_writeRow','native-finite-rows','I.row_section G.scalarValues_write','origin-normalization')
route('I.sum_meaning','native-finite-rows','G.term_meaning I.scalarValues_writeRow','origin-normalization')
route('I.matrix_meaning','native-finite-rows','I.sum_meaning I.readRow_nativeRow Drk.Logicality.NativeArithmetic.scalarSection_injective','origin-normalization')
route('I.problem_meaning','native-finite-rows','U.parameters_meaning I.matrix_meaning','origin-normalization')
route('I.problem_packet_view','native-finite-rows','P.valuationView_packet I.problem_meaning G.scalarValues_prepare','origin-normalization')
route('E.problem_iff_kernel','whole-expansion-equivalence','S.holds_iff_matrices E.eval_left E.eval_right S.evalSum_congr')
route('E.full_of_kernel','whole-expansion-equivalence','Finsupp.linearCombination_apply Finsupp.sum Finset.sum_apply Finset.sum_congr','pullback-definition-support')
route('E.kernel_of_full','whole-expansion-equivalence','Finsupp.linearCombination_single','pullback-definition-support')
route('E.problem_iff_full','whole-expansion-equivalence','E.problem_iff_kernel E.full_of_kernel E.kernel_of_full','pullback-definition-support')
route('E.full_of_accepted','arbitrary-expansion-proof','E.problem_iff_full S.check_sound','pullback-definition-support')
route('M.stored_packet_iff','native-stored-problem','Drk.Logicality.NativeArithmetic.naturalSection_injective B.decodeProblem_encode I.problem_packet_view','origin-normalization')
route('M.accepted_sound','arbitrary-numeric-proof','B.checkCode_problem S.check_sound')
route('M.stored_of_accepted','arbitrary-numeric-proof','M.stored_packet_iff M.accepted_sound','origin-normalization')
route('M.member_sound','arbitrary-native-member','M.accepted_sound','inherited-member-basis')
route('M.member_native','arbitrary-native-member','I.problem_packet_view M.member_sound','inherited-member-basis-and-origin')
route('M.member_iff','source-admission','P.packet_admissible_iff M.stored_of_accepted','predecessor-member_iff')
route('M.member_at','source-history','M.member_iff','predecessor-member_at')
route('M.member_history','source-history','M.member_iff P.packet_admissible_iff P.orbit_packet P.sourceView_packet M.member_at P.formula_section P.proof_section P.valuation_section','predecessor-member_history')
route('M.member_source_sections','source-history','P.packet_source_history','inherited-member-basis-and-origin')
route('M.member_four_returns','source-history','P.packet_four_returns M.member_iff','predecessor-member_four_returns')
route('M.member_exists_of_source','source-admission','M.member_iff','predecessor-member_exists_of_source')
route('M.member_exists','source-admission','M.member_exists_of_source','predecessor-member_exists')
route('T.full_statement_of_member','whole-expansion-native-member','E.problem_iff_full M.member_sound','inherited-member-basis')
route('T.native_statement_of_member','whole-expansion-native-member','M.member_native','inherited-member-basis-and-origin')
route('T.expansion_of_member','whole-expansion-native-member','T.full_statement_of_member','inherited-member-basis')
route('T.code_accepted','fixed-expansion-constructor','B.checkCode_encoded J.accepted')
route('T.solution_member_of_source','fixed-expansion-constructor','M.member_exists_of_source T.code_accepted','predecessor-solution_member_of_source')
route('T.solution_member','fixed-expansion-constructor','M.member_exists T.code_accepted','predecessor-solution_member')
route('T.solution_member_history','fixed-expansion-constructor','T.solution_member M.member_history T.full_statement_of_member P.orbit_packet T.native_statement_of_member M.member_at','predecessor-solution_member_history')
for n in ['T.code_accepted','T.solution_member_of_source','T.solution_member','T.solution_member_history']:
 routes[full(n)]['fixed_certificate_independence']=False
route('A.pullback_mem','external-shared-specification','Drk.FPL.GeneratedSectionPresentations.expansion_nonempty','expansion-existence-and-pullback-support')
route('A.transportedSection','external-shared-specification','A.pullback_mem','expansion-existence-and-pullback-support')
route('A.output','external-shared-specification','A.transportedSection Drk.FPL.CommutatorSelection.tangentGenerator','expansion-existence-and-pullback-support')
route('A.output_satisfies','external-shared-specification','A.output','specification-and-expansion-support')
route('A.unique_output','external-shared-specification','A.state_ext Drk.FPL.GeneratedSectionPresentations.expansion_nonempty','specification-and-expansion-existence')
route('A.exists_unique','external-shared-specification','A.output_satisfies A.unique_output A.output','specification-and-expansion-support')
route('A.exists_unique_of_accepted','external-arbitrary-accepted-assembly','A.exists_unique H.full_of_accepted E.full_of_accepted','specification-and-expansion-support')
fail=[]
for n,s in routes.items():
 if n not in graph:fail.append({'root':n,'missing_root':True});continue
 c=closure(n); missing=set(s['required'])-c; direct=set(s['direct_body'])-set(graph[n]['body_references'])
 if missing or direct:fail.append({'root':n,'missing_required':sorted(missing),'missing_direct':sorted(direct)})
fixed=set(read(A/'fixed-supplier-inventory.json'))
for n,s in routes.items():
 hits=sorted(closure(n)&fixed)
 if s['fixed_certificate_independence'] and hits:fail.append({'root':n,'unexpected_fixed':hits})
 s['observed_fixed_suppliers']=hits
sources=[Z/(x+'.lean') for x in ['NativeFiniteSumCore','NativeFiniteSumSemantics','NativeFiniteSumInterpretation','NativeFiniteSumMembership','NativeExpansionCore','NativeExpansionMeaning','NativeExpansionMembership']]+[W/'NativeSpecificationAssembly.lean']
out={'status':'passed' if not fail else 'failed-requirements-preserved','scope':'Independent source-derived requirements, exact context categories to be bound by combined policy; this is not a new Lean audit.',
 'sources':{str(p):sha(p) for p in sources},'graph_sha256':sha(A/'full-graph.json'),
 'route_count':len(routes),'routes':routes,'failures':fail}
(D/'source-route-proposal.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'route_count':len(routes),'failures':fail},indent=2))
