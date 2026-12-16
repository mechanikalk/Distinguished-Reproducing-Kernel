from pathlib import Path
import runpy,re
P=Path(__file__).resolve().parent
# Load only the literal constructor table, without rerunning the old generator.
import ast
mod=ast.parse((P/'make_joint_codecs.py').read_text());node=next(n for n in mod.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='specs' for t in n.targets));specs=ast.literal_eval(node.value)
s=(P/'NativeJointCodecs.lean').read_text()
for ty,ctors in specs.items():
 l=ty[0].lower()+ty[1:]
 proof=f'theorem {l}_wire_roundtrip (x : {ty}) : {l}FromWire ({l}ToWire x) = some x := by\n  induction x with\n'
 for ctor,fields in ctors:
  vs=[f'a{i}' for i in range(len(fields))];ihs=[f'ih{i}' for i,t in enumerate(fields) if t==ty];checks=[i for i,t in enumerate(fields) if t!='Nat']
  proof+=f'  | {ctor}'+(' '+' '.join(vs+ihs) if vs+ihs else '')+' =>\n'
  if not checks:proof+='    rfl\n';continue
  for step,i in enumerate(checks):
   remaining=checks[step:]
   args=[f'b{k}' if k in remaining else v for k,v in enumerate(vs)]
   expression=f'some ({ty}.{ctor}'+(' '+' '.join(args) if args else '')+')'
   for k in reversed(remaining):
    typ=fields[k];ll=typ[0].lower()+typ[1:];expression=f'({ll}FromWire ({ll}ToWire a{k}) >>= fun b{k} => {expression})'
   proof+=f'    change {expression} = _\n'
   if fields[i]==ty:lem=f'ih{i}'
   else:ll=fields[i][0].lower()+fields[i][1:];lem=f'{ll}_wire_roundtrip'
   proof+=f'    rw [{lem}]\n'
  proof+='    rfl\n'
 old=re.search(rf'theorem {l}_wire_roundtrip .*?(?=\ndef {l}PayloadCodec)',s,re.S).group(0)
 s=s.replace(old,proof+'\n')
(P/'NativeJointCodecs.lean').write_text(s)
