from pathlib import Path
P=Path(__file__).resolve().parent
specs={
'Ty': [('scalar',[]),('boolean',[]),('index',[]),('prod',['Ty','Ty']),('arrow',['Ty','Ty']),('list',['Ty'])],
'Term':[('bound',['Nat']),('free',['Nat']),('zero',[]),('one',[]),('boolean',['Bool']),('neg',['Term']),('add',['Term','Term']),('mul',['Term','Term']),('inv',['Term']),('star',['Term']),('pair',['Term','Term']),('fst',['Term']),('snd',['Term']),('lam',['Ty','Term']),('app',['Term','Term']),('nil',['Ty']),('cons',['Term','Term']),('map',['Term','Term']),('sum',['Term','Term']),('ite',['Term','Term','Term'])],
'Formula':[('truth',[]),('falsity',[]),('eq',['Term','Term']),('conj',['Formula','Formula']),('imp',['Formula','Formula']),('all',['Ty','Formula']),('ex',['Ty','Formula'])]}
s='''import NativeJointSentence
import Concise.NativeUniquePairCodecs

/-! Exact numeral codes for generic types, terms and formulas. Encoding the
joint sentence proves only that its complete syntax is recoverable. The
well-formed-code predicate checks types, not mathematical truth or proof. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeJointCodecs
open NativeJointSyntax
open NativeUniquePairCodecs
abbrev Wire := NativeGeometryCore.Term

def boolToWire (b : Bool) : Wire := .var (if b then 1 else 0)
def boolFromWire : Wire → Option Bool
  | .var 0 => some false
  | .var 1 => some true
  | _ => none

theorem bool_wire_roundtrip (b : Bool) : boolFromWire (boolToWire b) = some b := by
  cases b <;> rfl

'''
def nest(fields):
 if not fields:return '.zero'
 if len(fields)==1:return fields[0]
 return f'(.add {fields[0]} {nest(fields[1:])})'
def low(t):return t[0].lower()+t[1:]
for ty,ctors in specs.items():
 l=low(ty);s+=f'def {l}ToWire : {ty} → Wire\n'
 for tag,(ctor,fields) in enumerate(ctors):
  vs=[f'a{i}' for i in range(len(fields))]
  wires=[f'(.var {v})' if t=='Nat' else f'({low(t)}ToWire {v})' for t,v in zip(fields,vs)]
  s+=f'  | .{ctor}'+(' '+' '.join(vs) if vs else '')+f' => .add (.var {tag}) {nest(wires)}\n'
 s+=f'\ndef {l}FromWire : Wire → Option {ty}\n'
 for tag,(ctor,fields) in enumerate(ctors):
  vs=[f'a{i}' for i in range(len(fields))]
  pats=[f'(.var {v})' if t=='Nat' else v for t,v in zip(fields,vs)]
  pattern=f'  | .add (.var {tag}) {nest(pats)} => '
  checks=[(t,v) for t,v in zip(fields,vs) if t!='Nat']
  if not checks:s+=pattern+f'some (.{ctor}'+(' '+' '.join(vs) if vs else '')+')\n'
  else:
   s+=pattern+'do\n'
   for t,v in checks:s+=f'      let {v} ← {low(t)}FromWire {v}\n'
   s+=f'      return .{ctor} '+' '.join(vs)+'\n'
 s+='  | _ => none\n\n'
 helpers=['bool_wire_roundtrip'] if ty=='Term' else []
 if ty!='Ty':helpers+=['ty_wire_roundtrip']
 if ty=='Formula':helpers+=['term_wire_roundtrip']
 s+=f'theorem {l}_wire_roundtrip (x : {ty}) : {l}FromWire ({l}ToWire x) = some x := by\n'
 s+=f'  induction x <;> simp only [{l}ToWire, {l}FromWire, '+', '.join(helpers)+', *] <;> rfl\n\n'
 s+=f'def {l}PayloadCodec : Tokens.Codec {ty} where\n  tokens := fun x => Tokens.term.tokens ({l}ToWire x)\n  parse := fun ts => do\n    let (wire, rest) ← Tokens.term.parse ts\n    let x ← {l}FromWire wire\n    return (x, rest)\n  bounded := fun x => Tokens.term.bounded ({l}ToWire x)\n  roundtrip := by\n    intro x rest\n    change (Tokens.term.parse (Tokens.term.tokens ({l}ToWire x) ++ rest) >>= fun w =>\n      {l}FromWire w.1 >>= fun x => some (x, w.2)) = _\n    rw [Tokens.term.roundtrip]\n    change ({l}FromWire ({l}ToWire x) >>= fun x => some (x, rest)) = _\n    rw [{l}_wire_roundtrip]\n    rfl\n\n'
 tag={'Ty':12,'Term':13,'Formula':14}[ty]
 s+=f'def {l}Codec : Tokens.Codec {ty} := Tokens.tag {tag} (by decide) {l}PayloadCodec\n'
 s+=f'def encode{ty} (x : {ty}) : Nat := Tokens.encode {l}Codec x\n'
 s+=f'def decode{ty} (n : Nat) : Option {ty} := Tokens.decode {l}Codec n\n'
 s+=f'theorem decode{ty}_encode (x : {ty}) : decode{ty} (encode{ty} x) = some x :=\n  Tokens.decode_encode {l}Codec x\n'
 s+=f'theorem encode{ty}_injective {{a b : {ty}}} (h : encode{ty} a = encode{ty} b) : a = b :=\n  Tokens.encode_injective {l}Codec h\n\n'
s+='''/-- This is deliberately a syntax check, not proof acceptance. -/
def wellFormedCode (n : Nat) : Bool :=
  match decodeFormula n with
  | some f => wellFormed [] f
  | none => false

theorem wellFormedCode_encoded (f : Formula) :
    wellFormedCode (encodeFormula f) = wellFormed [] f := by
  unfold wellFormedCode
  rw [decodeFormula_encode]

def sentenceCode : Nat := encodeFormula NativeJointSentence.sentence

theorem sentenceCode_decoded : decodeFormula sentenceCode = some NativeJointSentence.sentence :=
  decodeFormula_encode _

theorem sentenceCode_well_formed : wellFormedCode sentenceCode = true := by
  exact (wellFormedCode_encoded _).trans NativeJointSentence.sentence_well_formed

end Concise.NativeJointCodecs
'''
(P/'NativeJointCodecs.lean').write_text(s.replace(', , *]', ', *]'))
