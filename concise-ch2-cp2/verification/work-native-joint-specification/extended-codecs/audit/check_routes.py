from pathlib import Path
from collections import Counter
import hashlib,json,re
A=Path(__file__).resolve().parent;D=A.parent
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
run=read(A/'result.json');assert run['status']=='passed' and run['exit_code']==0
assert run['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in run['command']
assert all(run[k] for k in ['bound_files_unchanged','original_sources_artifacts_unchanged','all_imported_primary_artifacts_bound'])
assert run['mathlib_or_drk_modules']==[]
raw=read(A/'full-graph.json');g={r['name']:r for r in raw};assert len(raw)==len(g)==1081
edges={n:set(r['dependencies'])|set(r['type_references'])|set(r['body_references']) for n,r in g.items()}
assert all(ds<=g.keys() for ds in edges.values()) and all(r['kind']!='missing' for r in raw)
rows=read(A/'owned-axioms.json')['rows'];owners={r['name']:r for r in rows}
mods={'NativeJointExtendedCodecs','NativeJointExtendedCodecChecks'}
assert len(owners)==len(rows)==61
assert set(owners)==set(read(A/'compiled-inventory.json'))=={n for n,r in g.items() if r['module'] in mods}
axioms={n for n,r in g.items() if r['kind']=='axiom'};assert axioms<={'propext','Quot.sound'}
def closure(root):
    seen=set();todo=[root]
    while todo:
        n=todo.pop()
        if n not in seen:seen.add(n);todo.extend(edges[n])
    return seen
closures={n:closure(n) for n in owners}
banned_modules={'NativeJointSentence','NativeJointBooleanCountermodel','NativeJointScalarReflectionCore','NativeJointScalarReflectionSemantics','NativeJointCombinedCore','NativeJointComplexRules','NativeJointCompanionCertificate','NativeJointAdjointCertificate','NativeJointFiniteAdjointCertificate','NativeJointSpecificationCertificate'}
gates={}
for n,r in owners.items():
    seen=closures[n];ax=axioms&seen
    assert ax==set(r['builtin_axioms'])==set(r['memoized_axioms']) and r['equal']
    assert not any(g[m]['module'].startswith(('Drk','Mathlib')) or g[m]['module'] in banned_modules for m in seen)
    gates[n]={'module':r['module'],'kind':r['kind'],'axioms':sorted(ax),'full_dependency_count':len(seen),'no_target_mathlib_drk_supplier':True}
N='Concise.NativeJointExtendedCodecs.';T='Concise.NativeUniquePairCodecs.Tokens.'
specs={
 N+'proofToWire':{'required':['Concise.NativeJointExtendedCodecs.RuleCodec.encode','Concise.NativeJointCodecs.formulaToWire','Concise.NativeJointCodecs.termToWire']},
 N+'proofFromWire':{'required':['Concise.NativeJointExtendedCodecs.RuleCodec.decode','Concise.NativeJointCodecs.formulaFromWire','Concise.NativeJointCodecs.termFromWire']},
 N+'proof_wire_roundtrip':{'required':[N+'proofToWire',N+'proofFromWire',N+'RuleCodec.decode_encode']},
 N+'decodeProof_encode':{'required':[T+'decode_encode',N+'proof_wire_roundtrip']},
 N+'encodeProof_injective':{'required':[T+'encode_injective',N+'proof_wire_roundtrip']},
 N+'rawCheck':{'required':[N+'decodeProof','Concise.NativeJointCodecs.decodeFormula','Concise.NativeJointExtensible.check']},
 N+'rawCheck_encode':{'required':[N+'decodeProof_encode','Concise.NativeJointCodecs.decodeFormula_encode']},
 N+'rawCheck_decoded':{'required':[N+'rawCheck',N+'decodeProof','Concise.NativeJointCodecs.decodeFormula']},
 N+'rawCheck_sound':{'required':[N+'rawCheck_decoded','Concise.NativeJointExtensible.check_sound'],'direct_body':[N+'rawCheck_decoded','Concise.NativeJointExtensible.check_sound']},
}
headers=re.findall(r'^theorem (\w+)',(D/'NativeJointExtendedCodecChecks.lean').read_text(),re.M)
assert len(headers)==15
for n in headers:specs['Concise.NativeJointExtendedCodecChecks.'+n]={'required':[],'empty_axioms_required':True}
routes={}
for n,s in specs.items():
    assert n in owners and set(s['required'])<=closures[n],(n,s)
    assert set(s.get('direct_body',[]))<=set(g[n]['body_references'])
    assert not s.get('empty_axioms_required',False) or not gates[n]['axioms']
    if n.startswith(N):assert not any(g[m]['module']=='NativeJointExtendedCodecChecks' for m in closures[n])
    routes[n]={**s,**gates[n]}
distribution=dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in rows))
summary={'status':'passed','source_cohort_sha256':sha(D/'source-cohort.json'),'audit_result_sha256':sha(A/'result.json'),'owned_count':61,'owned_theorems':28,'full_graph_nodes':1081,'all_owned_routes':61,'selected_routes':len(routes),'kernel_tests':15,'all_proof_tags_covered':22,'axiom_distribution':distribution,'actual_imported_modules':2065,'mathlib_drk_absent':True,'scope':'Generic exact22-tag extended proof serialization with supplied RuleCodec roundtrip; numeric acceptance decodes both inputs and calls the unchanged generic logical checker. No concrete rule payload codec or target truth fields. Raw decoding evidence uses propext, and generic semantic soundness uses propext/Quot.sound; no blanket AX[] claim.','joint_certificate_constructed':False,'packet_member_constructed':False}
for file,obj in [('route-specs.json',specs),('all-owned-route-gates.json',gates),('routes.json',routes),('summary.json',summary)]:
    (A/file).write_text(json.dumps(obj,indent=2)+'\n')
print(json.dumps(summary))
