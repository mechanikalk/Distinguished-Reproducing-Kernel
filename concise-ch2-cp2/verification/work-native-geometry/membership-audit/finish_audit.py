from pathlib import Path
from collections import deque,Counter
import json,hashlib
D=Path(__file__).resolve().parent;Q=D.parent;R=Q.parents[1]
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
run=read(D/'Audit-result.json');assert run['exit_code']==0 and run['inputs_sha256']==sha(D/'inputs.json') and run['bound_source_artifact_files_unchanged'] and run['main119_sources_unchanged']
for p,h in read(D/'inputs.json')['files'].items():assert sha(R/p)==h,p
raw=read(D/'full-graph.json');by={r['name']:r for r in raw};assert len(raw)==len(by)
ax=read(D/'owned-axioms.json');assert ax['owned_count']==136 and ax['status']=='passed'
owned={r['name']:r for r in ax['rows']};assert len(owned)==136
for r in owned.values():assert r['equal'] and r['builtin_axioms']==r['memoized_axioms'] and set(r['builtin_axioms'])<={'Classical.choice','Quot.sound','propext'}
old=read(D/'old-quadrance-theorems.json');checks=read(D/'audit-name-checks.json')
fixed={n for n in checks['exclusions'] if n.startswith(('Concise.NativeQuadranceCore.','Concise.NativeQuadranceMembership.'))}
base=set(checks['exclusions'])-fixed
prefixes=['Concise.ProjectionCoefficientSemantics.','Concise.ProjectionCoefficientCore.','Concise.ConstructiveCodecs.','Concise.SolutionMembership.']
context='Drk.FPL.CompactCubicSections.kernelSection_eq_synthesis'
fixed_allowed={'Concise.NativeQuadranceMembership.'+x for x in ['code','code_accepted','solution_member','solution_member_history']}
diags={'Concise.NativeGeometryCarried.'+x for x in ['packet_output','packet_history']}
cache={}
def closure(root):
 if root not in cache:
  seen=set();todo=[root]
  while todo:
   n=todo.pop()
   if n in seen:continue
   assert n in by,n;seen.add(n);todo+=by[n]['dependencies']
  cache[root]=seen
 return cache[root]
def path(root,target):
 pred={root:None};todo=deque([root])
 while todo:
  n=todo.popleft()
  if n==target:break
  for edge in ['type_references','body_references','dependencies']:
   for c in by[n][edge]:
    if c not in pred:pred[c]=(n,edge);todo.append(c)
 assert target in pred
 out=[];n=target
 while pred[n]:
  parent,edge=pred[n];out.append({'from':parent,'edge':edge,'to':n});n=parent
 return list(reversed(out))
allrows=[]
for n in owned:
 seen=closure(n);ban=base|(fixed if n not in fixed_allowed else set())
 assert not(seen&ban),(n,seen&ban)
 assert not{x for x in seen if any(x.startswith(p) for p in prefixes)},n
 assert (context in seen)==(n in diags),n
 allrows.append({'root':n,'closure_count':len(seen),'fixed_suppliers_present':sorted(seen&fixed),'original_kernel_context_present':[context] if context in seen else [],'original_kernel_context_path':path(n,context) if context in seen else [],'passed':True})
P='Concise.NativeGeometryPacket.';I='Concise.NativeGeometryInterpretation.';M='Concise.NativeGeometryMembership.';T='Concise.NativeQuadranceMembership.';C='Concise.NativeGeometryCarried.';N='Concise.NativeGeometryCodecs.';S='Concise.NativeGeometrySemantics.';Qm='Concise.NativeQuadranceMeaning.';Qc='Concise.NativeQuadranceCore.'
req={
P+'sourceView_packet':[P+'packet'],P+'valuationView_packet':[P+'valuationView',P+'packet'],
P+'packet_injective':['Drk.Logicality.NativeArithmetic.scalarSection_injective','Drk.Logicality.NativeArithmetic.naturalSection_injective'],
P+'packet_admissible_iff':[P+'prepare_admissible_iff'],P+'orbit_packet':[P+'successor_packet'],P+'packet_source_history':[P+'orbit_packet'],P+'packet_four_returns':[P+'orbit_packet','Drk.Logicality.Datum.four_returns'],
I+'term_meaning':['Drk.Logicality.NativeArithmetic.sectionProduct_scalarSection','Drk.Logicality.NativeArithmetic.scalarSection_add'],
I+'formula_meaning':[I+'term_meaning',I+'scalarValues_write','Drk.Logicality.NativeArithmetic.scalarSection_injective'],
I+'formula_packet_view':[P+'valuationView_packet',I+'formula_prepare'],I+'all_scalar_sections':[I+'ScalarSection','Drk.Logicality.NativeArithmetic.scalarSection'],
M+'stored_packet_iff':[N+'decodeFormula_encode',I+'formula_packet_view','Drk.Logicality.NativeArithmetic.naturalSection_injective'],
M+'accepted_sound':[N+'checkCode_formula',S+'check_sound'],M+'stored_of_accepted':[M+'stored_packet_iff',M+'accepted_sound'],M+'member_iff':[M+'stored_of_accepted',P+'packet_admissible_iff','Drk.Logicality.Datum.admissible_iff_reproduces'],M+'member_sound':[M+'accepted_sound'],M+'member_native':[I+'formula_packet_view',M+'member_sound'],M+'member_at':[M+'member_iff','Drk.Logicality.Datum.orbit_admissible'],M+'member_history':[M+'member_at',P+'orbit_packet',P+'sourceView_packet',P+'formula_section',P+'proof_section',P+'valuation_section'],M+'member_source_sections':[P+'packet_source_history'],M+'member_four_returns':[P+'packet_four_returns',M+'member_iff'],M+'member_exists':['Drk.Logicality.Datum.nonempty',M+'member_iff'],
T+'code_accepted':[N+'checkCode_encoded',Qc+'accepted'],T+'full_statement_of_member':[Qm+'sentence_iff',M+'member_sound'],T+'native_statement_of_member':[M+'member_native'],T+'solution_member':[M+'member_exists',T+'code_accepted'],T+'solution_member_history':[T+'solution_member',M+'member_history',T+'full_statement_of_member',T+'native_statement_of_member',M+'member_at'],
C+'scalar_sections_iff_points':['Concise.CarriedInterpretation.ofComplex','Concise.CarriedInterpretation.readout_ofComplex'],C+'all_carried_points':[I+'all_scalar_sections','Concise.CarriedInterpretation.ofComplex','Concise.CarriedInterpretation.readout_ofComplex'],C+'quadrance_spread_of_member':[T+'full_statement_of_member','Concise.GeometricNormalization.readout_quadrance','Concise.GeometricNormalization.readout_pointLineSpread','Concise.CarriedInterpretation.readout_injective'],C+'packet_at_eq_orbit':[P+'orbit_packet'],C+'packet_output':[P+'successor_packet','Concise.Geometry.solution'],C+'packet_history':[M+'member_history','Concise.Geometry.solution'],C+'quadrance_spread_in_history':[C+'quadrance_spread_of_member',C+'packet_at_eq_orbit',M+'member_at']}
specs={};routes=[]
for root,required in req.items():
 assert set(required)<=set(by[root]['body_references']),(root,set(required)-set(by[root]['body_references']))
 ban=base|({context})|(fixed if root not in fixed_allowed else set())
 expected=[context] if root in diags else []
 assert closure(root)&ban==set(expected),(root,closure(root)&ban)
 specs[root]={'group':'native_'+root.split('.')[1],'required':required,'direct_body':required,'forbidden':sorted(ban),'forbidden_prefixes':prefixes,'external_required':[],'diagnostic_only':root in diags,'diagnostic_expected_present':expected}
 routes.append({'root':root,'passed':True,'closure_count':len(closure(root)),'diagnostic_only':root in diags,'diagnostic_present':expected,'diagnostic_paths':{x:path(root,x) for x in expected}})
(D/'route-specs.json').write_text(json.dumps(specs,indent=2)+'\n')
result={'status':'passed','owners':136,'fresh_builtin_memo_queries':136,'module_counts':dict(Counter(r['module'] for r in owned.values())),'routes':routes,'all_owned_direction_checks':allrows,'exact_fixed_supplier_owners':sorted(fixed_allowed),'exact_original_kernel_context_owners':sorted(diags),'old_quadrance_theorems_excluded':old,'forbidden_base':sorted(base),'forbidden_prefixes':prefixes,'inputs_sha256':sha(D/'inputs.json'),'audit_result_sha256':sha(D/'Audit-result.json'),'full_graph_sha256':sha(D/'full-graph.json'),'owned_axioms_sha256':sha(D/'owned-axioms.json')}
(D/'routes.json').write_text(json.dumps(result,indent=2)+'\n')
review={'status':'passed','unresolved':[],'review_scope':'Independent source and mathematical scope review of five root-authored native membership modules, plus replay of their actual checked declarations full TYPE/BODY/constructor closures.','sources':{p.name:sha(p) for p in (Q/'membership').glob('Native*.lean')},'strict_build_summary_sha256':sha(Q/'membership/final-build-summary.json'),'findings':['Both raw syntax codes are decoded and the complete geometric Formula is checked; old NFormula/trace-code acceptance proxies are absent.','NativeFormula all ranges over every complex scalar section. The carried interpretation covers the existing finite number-line Point type via ofComplex/readout, not all projective-plane points.','Member truth is derived from arbitrary accepted code; member_iff exposes precisely source admissibility and acceptance. Complete source sections, formula/proof sections, valuation, orbit events and four returns persist.','The actual carried quadrance-plus-spread point equality uses new full native membership soundness and existing readout-definition comparisons, with no old QuadranceSpread theorem or old identity supplier.','Only four distinguished target code/existence owners use the fixed new proof. Arbitrary-code/member endpoints do not.','Exactly packet_output and packet_history inherit the original kernel synthesis theorem through existing Geometry.solution context; explicit paths are retained as diagnostics and no global original-kernel independence is claimed.','The same original execution datum, complex scalar model, Mathlib and standard Lean axioms remain. This is a new native-language membership extension, not elimination of the scalar foundation or a claim of axiom-free mathematics.'],'routes_sha256':sha(D/'routes.json'),'main_writes':False}
(D/'source-scope-review.json').write_text(json.dumps(review,indent=2)+'\n')
manifest={'status':'passed-frozen-private-membership-audit','source_and_artifact_inputs_sha256':sha(D/'inputs.json'),'owned_count':136,'routes':len(routes),'diagnostic_routes':2,'files':{p.name:sha(p) for p in D.iterdir() if p.is_file() and p.name!='manifest.json'},'scope':'Root five prototype modules only; canonical import-owner preservation and combined audit are separate.'}
(D/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'owners':136,'routes':len(routes),'manifest_sha256':sha(D/'manifest.json'),'routes_sha256':sha(D/'routes.json')}))
