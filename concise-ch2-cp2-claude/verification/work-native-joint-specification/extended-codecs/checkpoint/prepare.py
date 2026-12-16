from pathlib import Path
import re,json,hashlib
D=Path(__file__).resolve().parent;J=D.parent
p=J/'logic/NativeJointProofCodecs.lean';old=p.read_text()
mid=old[old.index('def proofToWire'):old.index('def rawCheck')]
mid=re.sub(r'\bProof\b(?!\.)',r'(Proof RuleCode)',mid)
names=['proofToWire','proofFromWire','proof_wire_roundtrip','proofPayloadCodec','proofCodec','encodeProof','decodeProof','decodeProof_encode','encodeProof_injective']
for name in names:mid=re.sub(r'\b'+name+r'\b',r'('+name+' codec)',mid)
for name in names:
    mid=mid.replace('def ('+name+' codec)', 'def '+name+' (codec : RuleCodec RuleCode)')
    mid=mid.replace('theorem ('+name+' codec)', 'theorem '+name+' (codec : RuleCodec RuleCode)')
mid=mid.replace('  | .funExt a0 => .add (.var 20) ((proofToWire codec) a0)',
'''  | .funExt a0 => .add (.var 20) ((proofToWire codec) a0)
  | .rule a0 => .add (.var 21) (.var (codec.encode a0))''')
mid=mid.replace('  | _ => none\n\ntheorem', '''  | .add (.var 21) (.var a0) => (codec.decode a0).map Proof.rule
  | _ => none

theorem''',1)
marker='\ndef proofPayloadCodec'
at=mid.index(marker)
mid=mid[:at]+'''  | rule code =>
    change (codec.decode (codec.encode code)).map Proof.rule = _
    rw [codec.decode_encode]
    rfl

'''+mid[at:]
mid=mid.replace('Tokens.tag 14 (by decide) (Tokens.tag 14 (by decide)',
                'Tokens.tag 14 (by decide) (Tokens.tag 13 (by decide)')
head='''import NativeJointExtensibleChecker
import NativeJointCodecs

/-! Exact numeral serialization of all 22 generic extended raw proof tags.
The rule payload codec is explicit and carries only a serialization roundtrip,
never a truth or acceptance assertion. Decoded proofs are checked normally. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeJointExtendedCodecs
open NativeJointSyntax NativeJointExtensible NativeJointCodecs NativeUniquePairCodecs

structure RuleCodec (RuleCode : Type) where
  encode : RuleCode → Nat
  decode : Nat → Option RuleCode
  decode_encode : ∀ code, decode (encode code) = some code

variable {RuleCode : Type}

'''
tail='''def rawCheck (codec : RuleCodec RuleCode) (inferRule : RuleInference RuleCode)
    (proofCode formulaCode : Nat) : Bool :=
  match decodeProof codec proofCode, decodeFormula formulaCode with
  | some p, some f => check inferRule p f
  | _, _ => false

theorem rawCheck_encode (codec : RuleCodec RuleCode) (inferRule : RuleInference RuleCode)
    (p : Proof RuleCode) (f : Formula) :
    rawCheck codec inferRule (encodeProof codec p) (encodeFormula f) = check inferRule p f := by
  unfold rawCheck
  rw [decodeProof_encode, decodeFormula_encode]

theorem rawCheck_decoded (codec : RuleCodec RuleCode) (inferRule : RuleInference RuleCode)
    (proofCode formulaCode : Nat) (h : rawCheck codec inferRule proofCode formulaCode = true) :
    ∃ p f, decodeProof codec proofCode = some p ∧ decodeFormula formulaCode = some f ∧
      check inferRule p f = true := by
  unfold rawCheck at h
  cases hp : decodeProof codec proofCode with
  | none => simp only [hp, Bool.false_eq_true] at h
  | some p =>
    cases hf : decodeFormula formulaCode with
    | none => simp only [hp, hf, Bool.false_eq_true] at h
    | some f =>
      simp only [hp, hf] at h
      exact ⟨p, f, rfl, rfl, h⟩

theorem rawCheck_sound (codec : RuleCodec RuleCode) (inferRule : RuleInference RuleCode)
    (ops : NativeJointTypedMeaning.ScalarOps Scalar)
    (hr : RuleSound (Index := Index) ops inferRule)
    (proofCode formulaCode : Nat) (h : rawCheck codec inferRule proofCode formulaCode = true) :
    ∃ f, decodeFormula formulaCode = some f ∧
      NativeJointTypedMeaning.RawHolds (Index := Index) ops .nil f := by
  obtain ⟨p, f, _, hf, hc⟩ := rawCheck_decoded codec inferRule proofCode formulaCode h
  exact ⟨f, hf, check_sound ops hr p f hc⟩

end Concise.NativeJointExtendedCodecs
'''
target=D/'NativeJointExtendedCodecs.lean';assert not target.exists();target.write_text(head+mid+tail)
(D/'preparation.json').write_text(json.dumps({'source_template':str(p),'source_template_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'scope':'Add generic explicit RuleCodec, tag21 rule leaf and separate numeral envelope14,13; existing old21 source untouched.'},indent=2)+'\n')
