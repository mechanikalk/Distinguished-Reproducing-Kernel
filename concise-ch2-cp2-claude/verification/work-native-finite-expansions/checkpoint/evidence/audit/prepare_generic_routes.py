from pathlib import Path
import json
D=Path(__file__).resolve().parent;G={r['name']:r for r in json.loads((D/'full-graph.json').read_text())};specs={}
def add(root,required,direct=None,group='generic-finite-sum'):
 specs[root]={'group':group,'required':required,'direct_body':required if direct is None else direct}
C='Concise.NativeFiniteSumCore.';S='Concise.NativeFiniteSumSemantics.';Q='Concise.NativeFiniteSumCodecs.';T='Concise.NativeUniquePairCodecs.Tokens.';E='Concise.NativeEqualitySemantics.'
add(C+'scopeTerms',['Concise.NativeUniquePairCore.equationTerms'])
add(C+'wellScoped',[C+'scopeTerms','Concise.NativeGeometryCore.independent'])
add(C+'check',[C+'wellScoped','Concise.NativeEqualityCore.check'])
add(S+'holds_iff_matrices',[S+'allParameters_self','Concise.NativeUniquePairSemantics.allParameters_of_forall'])
add(S+'eval_instantiate',['Concise.NativeGeometrySemantics.evalTerm_update_of_not_occurs'])
add(S+'scope_independent',['Concise.NativeUniquePairSemantics.independent_not_occurs'])
add(S+'guards_instantiate',[S+'eval_instantiate',S+'scope_independent'])
add(S+'premises_instantiate',[S+'eval_instantiate',S+'scope_independent','Concise.NativeUniquePairSemantics.equationTerms_mem'])
add(S+'check_matrix_sound',[E+'check_sound',S+'guards_instantiate',S+'premises_instantiate',S+'evalSum_congr'])
add(S+'check_sound',[S+'check_matrix_sound','Concise.NativeUniquePairSemantics.allParameters_of_forall'])
add(Q+'problemCodec',[Q+'problemWireCodec',Q+'problemToWire',Q+'problemFromWire',Q+'problem_wire_roundtrip',T+'map',T+'tag'],group='complete-finite-sum-codecs')
add(Q+'decodeProof_encode',[T+'decode_encode'],group='complete-finite-sum-codecs')
add(Q+'decodeProblem_encode',[T+'decode_encode'],group='complete-finite-sum-codecs')
add(Q+'encodeProof_injective',[T+'encode_injective'],group='complete-finite-sum-codecs')
add(Q+'encodeProblem_injective',[T+'encode_injective'],group='complete-finite-sum-codecs')
add(Q+'checkCode',[Q+'decodeProof',Q+'decodeProblem',C+'check'],group='complete-finite-sum-codecs')
add(Q+'checkCode_encoded',[Q+'decodeProof_encode',Q+'decodeProblem_encode'],group='complete-finite-sum-codecs')
add(Q+'checkCode_decoded',[Q+'decodeProof',Q+'decodeProblem',C+'check'],[],group='complete-finite-sum-codecs')
add(Q+'checkCode_problem',[Q+'checkCode_decoded',Q+'decodeProblem_encode'],group='complete-finite-sum-codecs')
A='Concise.NativeAdjointKernelMeaning.'
add(A+'kernel_of_accepted',[E+'check_sound',E+'eval_kernel',A+'eval_movedLabel',A+'eval_movedArgument'],group='generic-adjoint-kernel')
add(A+'kernel_adjoint',[A+'kernel_of_accepted','Concise.NativeAdjointKernelCore.certificate','Concise.NativeAdjointKernelCore.kernel_accepted'],group='fixed-adjoint-specialization')
for root in ['Concise.NativeAdjointKernelCore.overlap_accepted','Concise.NativeAdjointKernelCore.kernel_accepted','Concise.NativeExpansionCore.accepted']:
 add(root,['Concise.NativeEqualityCore.check'],[],group='computed-native-certificates')
def walk(n):
 reached=set();todo=[n]
 while todo:
  n=todo.pop()
  if n in reached:continue
  reached.add(n);todo+=G[n]['dependencies']
 return reached
fail=[]
for n,s in specs.items():
 r=walk(n);miss=set(s['required'])-r;dm=set(s['direct_body'])-set(G[n]['body_references'])
 if miss or dm:fail.append({'root':n,'missing_required':sorted(miss),'missing_direct':sorted(dm)})
(D/'generic-route-proposal.json').write_text(json.dumps({'status':'passed' if not fail else 'failed','routes':specs,'failures':fail},indent=2)+'\n');print(json.dumps(fail,indent=2));print('routes',len(specs));raise SystemExit(bool(fail))
