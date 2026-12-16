import NativeJointExtendedCodecs
import NativeJointCombinedCore
import NativeJointFiniteInference
import Concise.NativeEqualityCodecs

/-! Exact codecs for every field of the scalar-reflection, normalization,
computation and finite-sum rule payloads. Sum tags select syntax variants only;
no codec tag denotes a mathematical theorem or bypasses the actual checker. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeJointRuleCodecs
open NativeJointSyntax NativeJointCodecs NativeJointExtendedCodecs NativeUniquePairCodecs

/-- Disjoint prefix sum of arbitrary complete prefix codecs. -/
def tokenSum (a : Tokens.Codec A) (b : Tokens.Codec B) : Tokens.Codec (Sum A B) where
  tokens := fun x => match x with
    | .inl x => 0 :: a.tokens x
    | .inr y => 1 :: b.tokens y
  parse := fun ts => match ts with
    | 0 :: rest => do
        let (x, rest) ← a.parse rest
        return (.inl x, rest)
    | 1 :: rest => do
        let (y, rest) ← b.parse rest
        return (.inr y, rest)
    | _ => none
  bounded := by
    intro x
    cases x with
    | inl x => exact ⟨by decide, a.bounded x⟩
    | inr y => exact ⟨by decide, b.bounded y⟩
  roundtrip := by
    intro x rest
    cases x with
    | inl x =>
      change (a.parse (a.tokens x ++ rest) >>= fun v => some (Sum.inl v.1, v.2)) = _
      rw [a.roundtrip]
      rfl
    | inr y =>
      change (b.parse (b.tokens y ++ rest) >>= fun v => some (Sum.inr v.1, v.2)) = _
      rw [b.roundtrip]
      rfl

def toRuleCodec (c : Tokens.Codec A) : RuleCodec A where
  encode := Tokens.encode c
  decode := Tokens.decode c
  decode_encode := Tokens.decode_encode c

/-- Embed an arbitrary numeral codec without truncating the numeral. -/
def numericTokens (c : RuleCodec A) : Tokens.Codec A where
  tokens := fun x => Tokens.index.tokens (c.encode x)
  parse := fun ts => do
    let (n, rest) ← Tokens.index.parse ts
    let x ← c.decode n
    return (x, rest)
  bounded := fun x => Tokens.index.bounded (c.encode x)
  roundtrip := by
    intro x rest
    change (Tokens.index.parse (Tokens.index.tokens (c.encode x) ++ rest) >>= fun v =>
      c.decode v.1 >>= fun y => some (y, v.2)) = _
    rw [Tokens.index.roundtrip]
    change (c.decode (c.encode x) >>= fun y => some (y, rest)) = _
    rw [c.decode_encode]
    rfl

def sum (a : RuleCodec A) (b : RuleCodec B) : RuleCodec (Sum A B) :=
  toRuleCodec (tokenSum (numericTokens a) (numericTokens b))

abbrev ScalarWire := List Term × List Nat × List Nat × NativeEqualityCore.Proof × Term × Term

def scalarToWire (c : NativeJointScalarReflectionCore.RuleCode) : ScalarWire :=
  (c.atoms,c.equationIndices,c.guardIndices,c.proof,c.left,c.right)
def scalarFromWire (w : ScalarWire) : NativeJointScalarReflectionCore.RuleCode where
  atoms := w.1
  equationIndices := w.2.1
  guardIndices := w.2.2.1
  proof := w.2.2.2.1
  left := w.2.2.2.2.1
  right := w.2.2.2.2.2

theorem scalar_wire_roundtrip (c : NativeJointScalarReflectionCore.RuleCode) :
    scalarFromWire (scalarToWire c) = c := by cases c; rfl

def scalarWireCodec : Tokens.Codec ScalarWire :=
  Tokens.pair (Tokens.list termPayloadCodec)
    (Tokens.pair (Tokens.list Tokens.index)
      (Tokens.pair (Tokens.list Tokens.index)
        (Tokens.pair NativeEqualityCodecs.proofCodec (Tokens.pair termPayloadCodec termPayloadCodec))))
def scalarCodec : RuleCodec NativeJointScalarReflectionCore.RuleCode :=
  toRuleCodec (Tokens.map scalarWireCodec scalarToWire scalarFromWire scalar_wire_roundtrip)

abbrev NormalTerm := Nat × Nat × Term
abbrev NormalFormula := Nat × Nat × Formula
abbrev NormalWire := Sum NormalTerm (Sum NormalFormula NormalFormula)
def normalToWire : NativeJointNormalizationInference.RuleCode → NormalWire
  | .termEq p d t => .inl (p,d,t)
  | .restoreFormula p d f => .inr (.inl (p,d,f))
  | .normalizeFormula p d f => .inr (.inr (p,d,f))
def normalFromWire : NormalWire → NativeJointNormalizationInference.RuleCode
  | .inl (p,d,t) => .termEq p d t
  | .inr (.inl (p,d,f)) => .restoreFormula p d f
  | .inr (.inr (p,d,f)) => .normalizeFormula p d f

theorem normal_wire_roundtrip (c : NativeJointNormalizationInference.RuleCode) :
    normalFromWire (normalToWire c) = c := by cases c <;> rfl

def normalWireCodec : Tokens.Codec NormalWire :=
  tokenSum (Tokens.pair Tokens.index (Tokens.pair Tokens.index termPayloadCodec))
    (tokenSum (Tokens.pair Tokens.index (Tokens.pair Tokens.index formulaPayloadCodec))
      (Tokens.pair Tokens.index (Tokens.pair Tokens.index formulaPayloadCodec)))
def normalizationCodec : RuleCodec NativeJointNormalizationInference.RuleCode :=
  toRuleCodec (Tokens.map normalWireCodec normalToWire normalFromWire normal_wire_roundtrip)

abbrev UnaryBody := Ty × Term
abbrev ConsBody := Ty × Term × Term × Term
abbrev TermPair := Term × Term
abbrev TypedFormulaBody := Ty × Formula
abbrev ComputationWire := Sum UnaryBody (Sum ConsBody (Sum UnaryBody (Sum ConsBody
  (Sum TermPair (Sum TermPair (Sum Formula TypedFormulaBody))))))
def computationToWire : NativeJointComputationInference.RuleCode → ComputationWire
  | .mapNil a body => .inl (a,body)
  | .mapCons a body h t => .inr (.inl (a,body,h,t))
  | .sumNil a body => .inr (.inr (.inl (a,body)))
  | .sumCons a body h t => .inr (.inr (.inr (.inl (a,body,h,t))))
  | .iteTrue l r => .inr (.inr (.inr (.inr (.inl (l,r)))))
  | .iteFalse l r => .inr (.inr (.inr (.inr (.inr (.inl (l,r))))))
  | .booleanCases p => .inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))
  | .listInduction a p => .inr (.inr (.inr (.inr (.inr (.inr (.inr (a,p)))))))
def computationFromWire : ComputationWire → NativeJointComputationInference.RuleCode
  | .inl (a,body) => .mapNil a body
  | .inr (.inl (a,body,h,t)) => .mapCons a body h t
  | .inr (.inr (.inl (a,body))) => .sumNil a body
  | .inr (.inr (.inr (.inl (a,body,h,t)))) => .sumCons a body h t
  | .inr (.inr (.inr (.inr (.inl (l,r))))) => .iteTrue l r
  | .inr (.inr (.inr (.inr (.inr (.inl (l,r)))))) => .iteFalse l r
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => .booleanCases p
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (a,p))))))) => .listInduction a p

theorem computation_wire_roundtrip (c : NativeJointComputationInference.RuleCode) :
    computationFromWire (computationToWire c) = c := by cases c <;> rfl

def unaryBodyCodec : Tokens.Codec UnaryBody := Tokens.pair tyPayloadCodec termPayloadCodec
def consBodyCodec : Tokens.Codec ConsBody := Tokens.pair tyPayloadCodec
  (Tokens.pair termPayloadCodec (Tokens.pair termPayloadCodec termPayloadCodec))
def termPairCodec : Tokens.Codec TermPair := Tokens.pair termPayloadCodec termPayloadCodec
def computationWireCodec : Tokens.Codec ComputationWire :=
  tokenSum unaryBodyCodec (tokenSum consBodyCodec (tokenSum unaryBodyCodec
    (tokenSum consBodyCodec (tokenSum termPairCodec (tokenSum termPairCodec
      (tokenSum formulaPayloadCodec (Tokens.pair tyPayloadCodec formulaPayloadCodec)))))))
def computationCodec : RuleCodec NativeJointComputationInference.RuleCode :=
  toRuleCodec (Tokens.map computationWireCodec computationToWire computationFromWire computation_wire_roundtrip)

abbrev FiniteWire := Sum ConsBody ConsBody
def finiteToWire : NativeJointFiniteInference.RuleCode → FiniteWire
  | .sumCongruence a xs l r => .inl (a,xs,l,r)
  | .sumMap a xs f g => .inr (a,xs,f,g)
def finiteFromWire : FiniteWire → NativeJointFiniteInference.RuleCode
  | .inl (a,xs,l,r) => .sumCongruence a xs l r
  | .inr (a,xs,f,g) => .sumMap a xs f g

theorem finite_wire_roundtrip (c : NativeJointFiniteInference.RuleCode) :
    finiteFromWire (finiteToWire c) = c := by cases c <;> rfl

def finiteCodec : RuleCodec NativeJointFiniteInference.RuleCode :=
  toRuleCodec (Tokens.map (tokenSum consBodyCodec consBodyCodec)
    finiteToWire finiteFromWire finite_wire_roundtrip)

def combinedCodec : RuleCodec NativeJointCombinedCore.RuleCode :=
  sum scalarCodec (sum normalizationCodec computationCodec)
def finiteCombinedCodec : RuleCodec
    (Sum NativeJointCombinedCore.RuleCode NativeJointFiniteInference.RuleCode) :=
  sum combinedCodec finiteCodec

theorem scalar_roundtrip (c : NativeJointScalarReflectionCore.RuleCode) :
    scalarCodec.decode (scalarCodec.encode c) = some c := scalarCodec.decode_encode c
theorem normalization_roundtrip (c : NativeJointNormalizationInference.RuleCode) :
    normalizationCodec.decode (normalizationCodec.encode c) = some c := normalizationCodec.decode_encode c
theorem computation_roundtrip (c : NativeJointComputationInference.RuleCode) :
    computationCodec.decode (computationCodec.encode c) = some c := computationCodec.decode_encode c
theorem finite_roundtrip (c : NativeJointFiniteInference.RuleCode) :
    finiteCodec.decode (finiteCodec.encode c) = some c := finiteCodec.decode_encode c
theorem combined_roundtrip (c : NativeJointCombinedCore.RuleCode) :
    combinedCodec.decode (combinedCodec.encode c) = some c := combinedCodec.decode_encode c
theorem finite_combined_roundtrip
    (c : Sum NativeJointCombinedCore.RuleCode NativeJointFiniteInference.RuleCode) :
    finiteCombinedCodec.decode (finiteCombinedCodec.encode c) = some c := finiteCombinedCodec.decode_encode c

end Concise.NativeJointRuleCodecs
