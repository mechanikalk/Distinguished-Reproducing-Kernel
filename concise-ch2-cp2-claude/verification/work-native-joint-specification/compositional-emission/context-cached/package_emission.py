"""Package untrusted emitted declarations; this script proves nothing."""
from pathlib import Path
import collections,hashlib,json,re
D=Path(__file__).resolve().parent
J=D.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
raw=json.loads((D/'emission-raw.json').read_text())
entries=raw['entries'];nodes=raw['nodes'];root=raw['root']
assert [x['id'] for x in nodes]==list(range(len(nodes)))
assert all(c<n['id'] for n in nodes for c in n['children'])
assert nodes[root]['subtreeNodes']==len(nodes)==569
by_name={x['name']:x for x in entries}
assert len(by_name)==len(entries)
references=lambda text:set(re.findall(r'\bc(?:Data|Proof|Accepted)[0-9]+\b',text))
seen=set()
for e in entries:
    refs=references(e['source'])-{e['name']}
    assert refs<=seen,(e['name'],refs-seen)
    seen.add(e['name'])
ns='Concise.NativeJointCompositionalCertificate'
options='set_option genInjectivity false\nset_option backward.match.sparseCases false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
opening=f'namespace {ns}\nopen NativeJointSyntax NativeJointElaboration NativeJointSubstitution\nopen NativeJointStructuralChecker (checkTyped check)\n'
aliases='abbrev RuleCode := NativeJointSpecificationLiteral.RuleCode\nabbrev P := NativeJointExtensible.Proof RuleCode\nabbrev inferRule := NativeJointRuleUnion.infer NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule\n'
base_imports='import NativeJointStructuralCompositionMore\nimport NativeJointSpecificationLiteral\nimport NativeJointSentence\n'
closing=f'end {ns}\n'
G=D/'generated';G.mkdir()
chunks=[];pending=[];node_ids=[]
def flush():
    if not pending:return
    idx=len(chunks);module=f'NativeJointCompositionalChunk{idx:03d}'
    imports=base_imports if idx==0 else f'import {chunks[-1]["module"]}\n'
    text=imports+'\n'+options+opening+(aliases if idx==0 else '')+'\n'+'\n'.join(e['source'] for e in pending)+closing
    p=G/(module+'.lean');p.write_text(text)
    chunks.append({'id':idx,'module':module,'source':p.name,'source_sha256':sha(p),'sha256':sha(p),'node_ids':list(node_ids),'dependencies':[] if idx==0 else [chunks[-1]['module']],'source_bytes':p.stat().st_size,'declarations':[e['name'] for e in pending]})
    pending.clear();node_ids.clear()
for entry in entries:
    pending.append(entry)
    if entry['kind']=='accepted':
        node_ids.append(int(entry['name'][len('cAccepted'):]))
        if len(node_ids)==16:flush()
flush()
last=chunks[-1]['module']
identity='NativeJointCompositionalIdentity'
p=G/(identity+'.lean')
p.write_text(f'import {last}\n\n'+options+opening+
    f'theorem exact_raw_certificate : cProof{root} = NativeJointSpecificationLiteral.certificate := rfl\n'+closing+
    f'#print axioms {ns}.exact_raw_certificate\n')
stages=[{'id':len(chunks),'kind':'identity','module':identity,'source':p.name,'source_sha256':sha(p),'sha256':sha(p),'node_ids':[],'dependencies':[last],'source_bytes':p.stat().st_size}]
closed='NativeJointCompositionalAccepted';p=G/(closed+'.lean');target=nodes[root]['target']
p.write_text(f'import {identity}\n\n'+options+opening+
    f'theorem emitted_root_accepted : check inferRule cProof{root} NativeJointSentence.sentence = true :=\n'+
    f'  NativeJointStructuralComposition.close inferRule NativeJointSentence.sentence {target} cProof{root} (by rfl) cAccepted{root}\n'+
    'theorem accepted : check inferRule NativeJointSpecificationLiteral.certificate NativeJointSentence.sentence = true := by\n'+
    '  rw [← exact_raw_certificate]\n  exact emitted_root_accepted\n'+closing+
    f'#print axioms {ns}.emitted_root_accepted\n#print axioms {ns}.accepted\n')
stages.append({'id':len(chunks)+1,'kind':'closed_acceptance','module':closed,'source':p.name,'source_sha256':sha(p),'sha256':sha(p),'node_ids':[],'dependencies':[identity],'source_bytes':p.stat().st_size})
# A small actual subtree selected from the exact traversal, including a rule leaf.
def descendants(i):
    result={i}
    for c in nodes[i]['children']:result|=descendants(c)
    return result
candidates=[n for n in nodes if 3<=n['subtreeNodes']<=12 and any(nodes[i]['tag']=='rule' for i in descendants(n['id']))]
assert candidates
sample=min(candidates,key=lambda n:(n['subtreeNodes'],n['id']))
todo=[f'cAccepted{sample["id"]}'];required=set()
while todo:
    name=todo.pop()
    if name in required:continue
    required.add(name);todo+=list(references(by_name[name]['source'])-{name})
sample_entries=[e for e in entries if e['name'] in required]
S=D/'sample';S.mkdir();sample_module='NativeJointCompositionalActualSample';sample_source=S/(sample_module+'.lean')
def find_path(here,there):
    if here==there:return []
    for i,c in enumerate(nodes[here]['children']):
        result=find_path(c,there)
        if result is not None:return [i]+result
    return None
sample_path=find_path(root,sample['id']);assert sample_path is not None
path_helpers='''def proofChild : P → Nat → Option P
  | .absurd p, 0 | .conjLeft _ p, 0 | .conjRight _ p, 0
  | .impIntro p, 0 | .allIntro p, 0 | .allElim _ _ _ p, 0
  | .exIntro _ p, 0 | .eqSymm p, 0 | .funExt p, 0 => some p
  | .conjIntro p _, 0 | .impElim _ p _, 0 | .exElim _ _ p _, 0
  | .eqTrans _ p _, 0 | .eqSubst _ _ _ _ p _, 0 | .prodExt p _, 0 => some p
  | .conjIntro _ p, 1 | .impElim _ _ p, 1 | .exElim _ _ _ p, 1
  | .eqTrans _ _ p, 1 | .eqSubst _ _ _ _ _ p, 1 | .prodExt _ p, 1 => some p
  | _, _ => none
def proofAtPath : List Nat → P → Option P
  | [], p => some p
  | i :: rest, p => do proofAtPath rest (← proofChild p i)
'''
sample_source.write_text(base_imports+'\n'+options+opening+aliases+'\n'+'\n'.join(e['source'] for e in sample_entries)+closing+
    f'namespace {ns}\n'+path_helpers+
    f'theorem exact_actual_subtree : proofAtPath {sample_path} NativeJointSpecificationLiteral.certificate = some cProof{sample["id"]} := rfl\n'+closing+
    f'#print axioms {ns}.cAccepted{sample["id"]}\n#print axioms {ns}.exact_actual_subtree\n')
lean=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean')
plan={'schema_version':1,'status':'emitted-unverified','generated_root':str(G),'namespace':ns,
      'toolchain':{'executable':str(lean),'version':'4.29.1','sha256':sha(lean)},
      'emission_source':str(D/'NativeJointCompositionalEmit.lean'),'emission_source_sha256':sha(D/'NativeJointCompositionalEmit.lean'),
      'emission_raw_sha256':sha(D/'emission-raw.json'),'packaging_helper_sha256':sha(Path(__file__)),
      'modules':chunks,'stages':stages,'root':{'id':root,'proof':f'{ns}.cProof{root}','target':f'{ns}.{target}','typed_accepted':f'{ns}.cAccepted{root}','accepted':f'{ns}.accepted'},
      'original_literal':{'source':str(J/'proof-expansion/NativeJointSpecificationLiteral.lean'),'source_sha256':sha(J/'proof-expansion/NativeJointSpecificationLiteral.lean'),'artifact_sha256':sha(J/'proof-expansion/NativeJointSpecificationLiteral.olean')},
      'sample':{'node':sample,'module':sample_module,'source':str(sample_source),'source_sha256':sha(sample_source),'node_ids':sorted(descendants(sample['id'])),'literal_path':sample_path,'source_bytes':sample_source.stat().st_size},
      'totals':{'proof_nodes':len(nodes),'shared_data':raw['data_count'],'chunks':len(chunks),'chunk_bytes':sum(c['source_bytes'] for c in chunks),'max_chunk_bytes':max(c['source_bytes'] for c in chunks),'root_stage_bytes':sum(s['source_bytes'] for s in stages),'tag_counts':dict(collections.Counter(n['tag'] for n in nodes))},
      'trust':'All generated source is untrusted until separately kernel compiled. Exact root identity is an explicit independent rfl theorem; serializer provenance is not acceptance evidence.'}
(D/'build-plan.json').write_text(json.dumps(plan,indent=2)+'\n')
print(json.dumps({'build_plan_sha256':sha(D/'build-plan.json'),'totals':plan['totals'],'sample':plan['sample']},indent=2))
