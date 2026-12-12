import NativePositiveCertificates
import NativeJointRuleCodecs
import NativeJointBooleanProofCodecs

/-! Complete payload and proof codecs for the extended calculus. Sum tags only
select inference syntax. Every natural, term and projection bit is serialized;
no tag supplies a theorem. Numerical acceptance follows exact decoding and the
actual Boolean check of each proof tree. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativePositiveCodecs
open NativeJointSyntax NativeJointExtensible NativeJointCodecs NativeJointExtendedCodecs
open NativeUniquePairCodecs NativeJointRuleCodecs NativePositiveCore NativePositiveCertificates

def boolTokens : Tokens.Codec Bool where
  tokens := fun b => [if b then 1 else 0]
  parse := fun ts => match ts with
    | 0 :: rest => some (false, rest)
    | 1 :: rest => some (true, rest)
    | _ => none
  bounded := by intro b; cases b <;> exact ⟨by decide, True.intro⟩
  roundtrip := by intro b rest; cases b <;> rfl

abbrev Wire := Sum (Nat × Term × Term × Bool) Nat

def toWire : NativePositiveCore.RuleCode → Wire
  | .normZero i a b first => .inl (i,a,b,first)
  | .numeralNonzero n => .inr n

def fromWire : Wire → NativePositiveCore.RuleCode
  | .inl (i,a,b,first) => .normZero i a b first
  | .inr n => .numeralNonzero n

theorem wire_roundtrip (c : NativePositiveCore.RuleCode) : fromWire (toWire c) = c := by
  cases c <;> rfl

def wireCodec : Tokens.Codec Wire := tokenSum
  (Tokens.pair Tokens.index (Tokens.pair termPayloadCodec (Tokens.pair termPayloadCodec boolTokens)))
  Tokens.index

def positiveCodec : RuleCodec NativePositiveCore.RuleCode :=
  toRuleCodec (Tokens.map wireCodec toWire fromWire wire_roundtrip)

def codec : RuleCodec ExtendedRuleCode := NativeJointRuleCodecs.sum finiteCombinedCodec positiveCodec

def checkCode : Nat → Nat → Bool := NativeJointBooleanProofCodecs.rawCheck codec extendedInfer

def anisotropyFormulaCode : Nat := encodeFormula anisotropySentence
def anisotropyProofCode : Nat := encodeProof codec anisotropyCertificate

def nonzeroTwoFormulaCode : Nat := encodeFormula nonzeroTwoSentence
def nonzeroTwoProofCode : Nat := encodeProof codec nonzeroTwoCertificate

def halvingFormulaCode : Nat := encodeFormula halvingSentence
def halvingProofCode : Nat := encodeProof codec halvingCertificate

theorem anisotropy_formula_decodes : decodeFormula anisotropyFormulaCode = some anisotropySentence :=
  decodeFormula_encode anisotropySentence
theorem anisotropy_proof_decodes : decodeProof codec anisotropyProofCode = some anisotropyCertificate :=
  decodeProof_encode codec anisotropyCertificate
theorem nonzeroTwo_formula_decodes : decodeFormula nonzeroTwoFormulaCode = some nonzeroTwoSentence :=
  decodeFormula_encode nonzeroTwoSentence
theorem nonzeroTwo_proof_decodes : decodeProof codec nonzeroTwoProofCode = some nonzeroTwoCertificate :=
  decodeProof_encode codec nonzeroTwoCertificate
theorem halving_formula_decodes : decodeFormula halvingFormulaCode = some halvingSentence :=
  decodeFormula_encode halvingSentence
theorem halving_proof_decodes : decodeProof codec halvingProofCode = some halvingCertificate :=
  decodeProof_encode codec halvingCertificate

theorem anisotropy_code_accepted : checkCode anisotropyProofCode anisotropyFormulaCode = true :=
  (NativeJointBooleanProofCodecs.rawCheck_encode codec extendedInfer anisotropyCertificate
    anisotropySentence).trans anisotropy_accepted

theorem nonzeroTwo_code_accepted : checkCode nonzeroTwoProofCode nonzeroTwoFormulaCode = true :=
  (NativeJointBooleanProofCodecs.rawCheck_encode codec extendedInfer nonzeroTwoCertificate
    nonzeroTwoSentence).trans nonzeroTwo_accepted

theorem halving_code_accepted : checkCode halvingProofCode halvingFormulaCode = true :=
  (NativeJointBooleanProofCodecs.rawCheck_encode codec extendedInfer halvingCertificate
    halvingSentence).trans halving_accepted

end Concise.NativePositiveCodecs
