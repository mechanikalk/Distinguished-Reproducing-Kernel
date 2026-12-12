"""Generate the transparent structural codec for all raw logical proof tags."""
from pathlib import Path
D=Path(__file__).resolve().parent
constructors=[('hyp',['Nat']),('truth',[]),('absurd',['Proof']),('conjIntro',['Proof','Proof']),
 ('conjLeft',['Formula','Proof']),('conjRight',['Formula','Proof']),('impIntro',['Proof']),
 ('impElim',['Formula','Proof','Proof']),('allIntro',['Proof']),
 ('allElim',['Ty','Formula','Term','Proof']),('exIntro',['Term','Proof']),
 ('exElim',['Ty','Formula','Proof','Proof']),('eqRefl',[]),('eqSymm',['Proof']),
 ('eqTrans',['Term','Proof','Proof']),('eqSubst',['Ty','Formula','Term','Term','Proof','Proof']),
 ('beta',[]),('fstPair',[]),('sndPair',[]),('prodExt',['Proof','Proof']),('funExt',['Proof'])]
to={'Nat':lambda x:f'.var {x}','Proof':lambda x:f'proofToWire {x}',
    'Ty':lambda x:f'tyToWire {x}','Term':lambda x:f'termToWire {x}',
    'Formula':lambda x:f'formulaToWire {x}'}
frm={'Proof':'proofFromWire','Ty':'tyFromWire','Term':'termFromWire','Formula':'formulaFromWire'}
rt={'Proof':None,'Ty':'ty_wire_roundtrip','Term':'term_wire_roundtrip','Formula':'formula_wire_roundtrip'}
def nest(xs):
 if not xs:return '.zero'
 if len(xs)==1:return xs[0]
 return f'.add ({xs[0]}) ({nest(xs[1:])})'
out=['import NativeJointProofChecker','import NativeJointCodecs','',
 '/-! Exact numeral proof codes and numeric logical proof checking. No numeric',
 'code is accepted merely because it is well formed. -/',
 'set_option genInjectivity false','set_option backward.match.sparseCases false',
 'namespace Concise.NativeJointProofCodecs',
 'open NativeJointSyntax NativeJointProofChecker NativeJointCodecs NativeUniquePairCodecs',
 '', 'def proofToWire : Proof → Wire']
for tag,(name,types) in enumerate(constructors):
 args=[f'a{i}' for i in range(len(types))]
 out.append(f'  | .{name}'+(' '+' '.join(args) if args else '')+f' => .add (.var {tag}) ({nest([to[t](a) for t,a in zip(types,args)])})')
out+=['','def proofFromWire : Wire → Option Proof']
for tag,(name,types) in enumerate(constructors):
 args=[f'a{i}' for i in range(len(types))]
 pattern=nest([f'.var {a}' if t=='Nat' else a for t,a in zip(types,args)])
 ctor='.'+name+(' '+' '.join(args) if args else '')
 if all(t=='Nat' for t in types):out.append(f'  | .add (.var {tag}) ({pattern}) => some ({ctor})')
 else:
  out.append(f'  | .add (.var {tag}) ({pattern}) => do')
  for t,a in zip(types,args):
   if t!='Nat':out.append(f'      let {a} ← {frm[t]} {a}')
  out.append(f'      return {ctor}')
out+=['  | _ => none','','theorem proof_wire_roundtrip (p : Proof) : proofFromWire (proofToWire p) = some p := by','  induction p with']
for name,types in constructors:
 args=[f'a{i}' for i in range(len(types))];ihs=[f'ih{i}' for i,t in enumerate(types) if t=='Proof']
 out.append(f'  | {name}'+(' '+' '.join(args+ihs) if args+ihs else '')+' =>')
 if all(t=='Nat' for t in types):out.append('    rfl');continue
 steps=[(i,t,a) for i,(t,a) in enumerate(zip(types,args)) if t!='Nat']
 def expr(done):
  tail='some (Proof.'+name+(' '+' '.join(args) if args else '')+')'
  for i,t,a in reversed(steps[done:]):tail=f'({frm[t]} ({to[t](a)}) >>= fun {a} => {tail})'
  return tail
 for k,(i,t,a) in enumerate(steps):
  out.append(f'    change {expr(k)} = _')
  out.append(f'    rw [{"ih"+str(i) if t=="Proof" else rt[t]}]')
 out.append('    rfl')
out+=['','def proofPayloadCodec : Tokens.Codec Proof where',
 '  tokens := fun p => Tokens.term.tokens (proofToWire p)',
 '  parse := fun ts => do',
 '    let (wire, rest) ← Tokens.term.parse ts',
 '    let p ← proofFromWire wire',
 '    return (p, rest)',
 '  bounded := fun p => Tokens.term.bounded (proofToWire p)',
 '  roundtrip := by',
 '    intro p rest',
 '    change (Tokens.term.parse (Tokens.term.tokens (proofToWire p) ++ rest) >>= fun w =>',
 '      proofFromWire w.1 >>= fun q => some (q, w.2)) = _',
 '    rw [Tokens.term.roundtrip]',
 '    change (proofFromWire (proofToWire p) >>= fun q => some (q, rest)) = _',
 '    rw [proof_wire_roundtrip]',
 '    rfl','',
 'def proofCodec : Tokens.Codec Proof := Tokens.tag 14 (by decide) (Tokens.tag 14 (by decide) proofPayloadCodec)',
 'def encodeProof (p : Proof) : Nat := Tokens.encode proofCodec p',
 'def decodeProof (n : Nat) : Option Proof := Tokens.decode proofCodec n',
 'theorem decodeProof_encode (p : Proof) : decodeProof (encodeProof p) = some p :=',
 '  Tokens.decode_encode proofCodec p',
 'theorem encodeProof_injective {p q : Proof} (h : encodeProof p = encodeProof q) : p = q :=',
 '  Tokens.encode_injective proofCodec h','',
 'def rawCheck (proofCode formulaCode : Nat) : Bool :=',
 '  match decodeProof proofCode, decodeFormula formulaCode with',
 '  | some p, some f => NativeJointProofChecker.check p f',
 '  | _, _ => false','',
 'theorem rawCheck_encode (p : Proof) (f : Formula) :',
 '    rawCheck (encodeProof p) (encodeFormula f) = NativeJointProofChecker.check p f := by',
 '  unfold rawCheck',
 '  rw [decodeProof_encode, decodeFormula_encode]','',
 'theorem rawCheck_sound (ops : NativeJointTypedMeaning.ScalarOps Scalar)',
 '    (proofCode formulaCode : Nat) (h : rawCheck proofCode formulaCode = true) :',
 '    ∃ f, decodeFormula formulaCode = some f ∧',
 '      NativeJointTypedMeaning.RawHolds (Index := Index) ops .nil f := by',
 '  unfold rawCheck at h',
 '  cases hp : decodeProof proofCode with',
 '  | none => simp only [hp, Bool.false_eq_true] at h',
 '  | some p =>',
 '    cases hf : decodeFormula formulaCode with',
 '    | none => simp only [hp, hf, Bool.false_eq_true] at h',
 '    | some f =>',
 '      simp only [hp, hf] at h',
 '      exact ⟨f, rfl, check_sound ops p f h⟩','',
 'end Concise.NativeJointProofCodecs','']
(D/'NativeJointProofCodecs.lean').write_text('\n'.join(out))
