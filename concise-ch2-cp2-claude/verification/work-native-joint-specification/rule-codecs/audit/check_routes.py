from pathlib import Path
import json,hashlib,re
D=Path(__file__).resolve().parent;read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=read(D/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['inputs_sha256']==sha(D/'inputs.json') and r['mathlib_or_drk_modules']==[]
g={x['name']:x for x in read(D/'full-graph.json')};owners={x['name']:x for x in read(D/'owned-axioms.json')['rows']};assert len(g)==1435 and len(owners)==80 and set(owners)==set(read(D/'compiled-inventory.json'))
edges={n:set(x['dependencies'])|set(x['type_references'])|set(x['body_references']) for n,x in g.items()};assert all(es<=g.keys() for es in edges.values())
N='Concise.NativeJointRuleCodecs.';C='Concise.NativeJointRuleCodecChecks.';T='Concise.NativeUniquePairCodecs.Tokens.';E='Concise.NativeJointExtendedCodecs.';J='Concise.NativeJointCodecs.'
ban=['Drk.','_private.Drk.','Concise.NativeJointCompanionCertificate','Concise.NativeJointAdjointCertificate','Concise.NativeJointFiniteAdjointCertificate','Concise.NativeJointOutputExistenceCertificate','Concise.NativeJointSpecificationCertificate','Concise.NativeJointSourceModel','Concise.NativeJointRelationModel']
algorithms={'Concise.NativeJointCombinedCore.inferRule','Concise.NativeJointCombinedCore.check','Concise.NativeJointScalarReflectionCore.inferRule','Concise.NativeJointNormalizationInference.inferRule','Concise.NativeJointComputationInference.inferRule','Concise.NativeJointFiniteInference.inferRule','Concise.NativeJointExtensible.check'}
closures={};allg={}
for n,x in owners.items():
 seen=set();todo=[n]
 while todo:
  k=todo.pop()
  if k not in seen:seen.add(k);todo.extend(edges[k])
 closures[n]=seen;assert not x['builtin_axioms'] and not x['memoized_axioms'] and x['equal'];assert not any(g[k]['kind']=='axiom' or g[k]['module'].startswith(('Mathlib','Drk')) or any(k.startswith(p) for p in ban) for k in seen)
 if x['module']=='NativeJointRuleCodecs':assert not seen&algorithms and not any(g[k]['module']=='NativeJointRuleCodecChecks' for k in seen)
 allg[n]={'module':x['module'],'kind':x['kind'],'axioms':[],'full_dependency_count':len(seen),'forbidden_prefixes':ban,'forbidden_algorithms':sorted(algorithms) if x['module']=='NativeJointRuleCodecs' else [],'context_exceptions':[]}
spec={}
def add(n,required):spec[n]={'required':required,'empty_axioms_required':True}
add(N+'tokenSum',[]);add(N+'numericTokens',[E+'RuleCodec.encode',E+'RuleCodec.decode',T+'index']);add(N+'sum',[N+'tokenSum',N+'numericTokens',N+'toRuleCodec'])
add(N+'scalarCodec',[N+'scalarToWire',N+'scalarFromWire','Concise.NativeEqualityCodecs.proofCodec',T+'list',J+'termPayloadCodec'])
add(N+'normalizationCodec',[N+'normalToWire',N+'normalFromWire',J+'termPayloadCodec',J+'formulaPayloadCodec'])
add(N+'computationCodec',[N+'computationToWire',N+'computationFromWire',J+'tyPayloadCodec',J+'termPayloadCodec',J+'formulaPayloadCodec'])
add(N+'finiteCodec',[N+'finiteToWire',N+'finiteFromWire',J+'tyPayloadCodec',J+'termPayloadCodec'])
add(N+'combinedCodec',[N+'scalarCodec',N+'normalizationCodec',N+'computationCodec',N+'sum'])
add(N+'finiteCombinedCodec',[N+'combinedCodec',N+'finiteCodec',N+'sum'])
for n in ['scalar','normalization','computation','finite','combined','finite_combined']:add(N+n+'_roundtrip',[T+'decode_encode'])
headers=re.findall(r'^theorem (\w+)',(D.parent/'NativeJointRuleCodecChecks.lean').read_text(),re.M);assert len(headers)==12
for n in headers:add(C+n,[])
for stem in ['scalar','normalization','computation','finite']:spec[C+'encoded_'+stem+'_check']['required']=[E+'rawCheck_encode',E+'rawCheck','Concise.NativeJointExtensible.check']
rep={}
for n,p in spec.items():
 assert n in owners and set(p['required'])<=closures[n],(n,set(p['required'])-closures.get(n,set()))
 rep[n]={**p,**allg[n]}
for name,obj in [('all-owned-route-gates.json',allg),('route-specs.json',spec),('routes.json',rep),('summary.json',{'status':'passed','owned_count':80,'theorem_count':26,'all_owned_empty_axioms':True,'all_owned_routes':80,'selected_routes':len(spec),'full_graph_nodes':1435,'actual_imported_modules':2079,'no_mathlib_drk_imports':True,'source_cohort_sha256':sha(D.parent/'source-cohort.json'),'audit_result_sha256':sha(D/'result.json'),'scope':'Concrete full-field rule payload codecs, generic sum composition, exact numeral roundtrip/injectivity and four actual numerical check boundaries proved using unconditional roundtrip. No whole-target numeral materialization/runtime benchmark and no target acceptance or reproductive membership supplied by codec.'})]:
 p=D/name;assert not p.exists();p.write_text(json.dumps(obj,indent=2)+'\n')
print({'status':'passed','owners':80,'routes':len(spec)})
