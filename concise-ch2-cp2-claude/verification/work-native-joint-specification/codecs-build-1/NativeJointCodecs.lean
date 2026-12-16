import NativeJointSentence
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

def tyToWire : Ty → Wire
  | .scalar => .add (.var 0) .zero
  | .boolean => .add (.var 1) .zero
  | .index => .add (.var 2) .zero
  | .prod a0 a1 => .add (.var 3) (.add (tyToWire a0) (tyToWire a1))
  | .arrow a0 a1 => .add (.var 4) (.add (tyToWire a0) (tyToWire a1))
  | .list a0 => .add (.var 5) (tyToWire a0)

def tyFromWire : Wire → Option Ty
  | .add (.var 0) .zero => some (.scalar)
  | .add (.var 1) .zero => some (.boolean)
  | .add (.var 2) .zero => some (.index)
  | .add (.var 3) (.add a0 a1) => do
      let a0 ← tyFromWire a0
      let a1 ← tyFromWire a1
      return .prod a0 a1
  | .add (.var 4) (.add a0 a1) => do
      let a0 ← tyFromWire a0
      let a1 ← tyFromWire a1
      return .arrow a0 a1
  | .add (.var 5) a0 => do
      let a0 ← tyFromWire a0
      return .list a0
  | _ => none

theorem ty_wire_roundtrip (x : Ty) : tyFromWire (tyToWire x) = some x := by
  induction x <;> simp only [tyToWire, tyFromWire, bool_wire_roundtrip, Option.bind_some, *]

def tyPayloadCodec : Tokens.Codec Ty where
  tokens := fun x => Tokens.term.tokens (tyToWire x)
  parse := fun ts => do
    let (wire, rest) ← Tokens.term.parse ts
    let x ← tyFromWire wire
    return (x, rest)
  bounded := fun x => Tokens.term.bounded (tyToWire x)
  roundtrip := by
    intro x rest
    change (Tokens.term.parse (Tokens.term.tokens (tyToWire x) ++ rest) >>= fun w =>
      tyFromWire w.1 >>= fun x => some (x, w.2)) = _
    rw [Tokens.term.roundtrip]
    change (tyFromWire (tyToWire x) >>= fun x => some (x, rest)) = _
    rw [ty_wire_roundtrip]
    rfl

def tyCodec : Tokens.Codec Ty := Tokens.tag 13 (by decide) tyPayloadCodec
def encodeTy (x : Ty) : Nat := Tokens.encode tyCodec x
def decodeTy (n : Nat) : Option Ty := Tokens.decode tyCodec n
theorem decodeTy_encode (x : Ty) : decodeTy (encodeTy x) = some x :=
  Tokens.decode_encode tyCodec x
theorem encodeTy_injective {a b : Ty} (h : encodeTy a = encodeTy b) : a = b :=
  Tokens.encode_injective tyCodec h

def termToWire : Term → Wire
  | .bound a0 => .add (.var 0) (.var a0)
  | .free a0 => .add (.var 1) (.var a0)
  | .zero => .add (.var 2) .zero
  | .one => .add (.var 3) .zero
  | .boolean a0 => .add (.var 4) (boolToWire a0)
  | .neg a0 => .add (.var 5) (termToWire a0)
  | .add a0 a1 => .add (.var 6) (.add (termToWire a0) (termToWire a1))
  | .mul a0 a1 => .add (.var 7) (.add (termToWire a0) (termToWire a1))
  | .inv a0 => .add (.var 8) (termToWire a0)
  | .star a0 => .add (.var 9) (termToWire a0)
  | .pair a0 a1 => .add (.var 10) (.add (termToWire a0) (termToWire a1))
  | .fst a0 => .add (.var 11) (termToWire a0)
  | .snd a0 => .add (.var 12) (termToWire a0)
  | .lam a0 a1 => .add (.var 13) (.add (tyToWire a0) (termToWire a1))
  | .app a0 a1 => .add (.var 14) (.add (termToWire a0) (termToWire a1))
  | .nil a0 => .add (.var 15) (tyToWire a0)
  | .cons a0 a1 => .add (.var 16) (.add (termToWire a0) (termToWire a1))
  | .map a0 a1 => .add (.var 17) (.add (termToWire a0) (termToWire a1))
  | .sum a0 a1 => .add (.var 18) (.add (termToWire a0) (termToWire a1))
  | .ite a0 a1 a2 => .add (.var 19) (.add (termToWire a0) (.add (termToWire a1) (termToWire a2)))

def termFromWire : Wire → Option Term
  | .add (.var 0) (.var a0) => some (.bound a0)
  | .add (.var 1) (.var a0) => some (.free a0)
  | .add (.var 2) .zero => some (.zero)
  | .add (.var 3) .zero => some (.one)
  | .add (.var 4) a0 => do
      let a0 ← boolFromWire a0
      return .boolean a0
  | .add (.var 5) a0 => do
      let a0 ← termFromWire a0
      return .neg a0
  | .add (.var 6) (.add a0 a1) => do
      let a0 ← termFromWire a0
      let a1 ← termFromWire a1
      return .add a0 a1
  | .add (.var 7) (.add a0 a1) => do
      let a0 ← termFromWire a0
      let a1 ← termFromWire a1
      return .mul a0 a1
  | .add (.var 8) a0 => do
      let a0 ← termFromWire a0
      return .inv a0
  | .add (.var 9) a0 => do
      let a0 ← termFromWire a0
      return .star a0
  | .add (.var 10) (.add a0 a1) => do
      let a0 ← termFromWire a0
      let a1 ← termFromWire a1
      return .pair a0 a1
  | .add (.var 11) a0 => do
      let a0 ← termFromWire a0
      return .fst a0
  | .add (.var 12) a0 => do
      let a0 ← termFromWire a0
      return .snd a0
  | .add (.var 13) (.add a0 a1) => do
      let a0 ← tyFromWire a0
      let a1 ← termFromWire a1
      return .lam a0 a1
  | .add (.var 14) (.add a0 a1) => do
      let a0 ← termFromWire a0
      let a1 ← termFromWire a1
      return .app a0 a1
  | .add (.var 15) a0 => do
      let a0 ← tyFromWire a0
      return .nil a0
  | .add (.var 16) (.add a0 a1) => do
      let a0 ← termFromWire a0
      let a1 ← termFromWire a1
      return .cons a0 a1
  | .add (.var 17) (.add a0 a1) => do
      let a0 ← termFromWire a0
      let a1 ← termFromWire a1
      return .map a0 a1
  | .add (.var 18) (.add a0 a1) => do
      let a0 ← termFromWire a0
      let a1 ← termFromWire a1
      return .sum a0 a1
  | .add (.var 19) (.add a0 (.add a1 a2)) => do
      let a0 ← termFromWire a0
      let a1 ← termFromWire a1
      let a2 ← termFromWire a2
      return .ite a0 a1 a2
  | _ => none

theorem term_wire_roundtrip (x : Term) : termFromWire (termToWire x) = some x := by
  induction x <;> simp only [termToWire, termFromWire, bool_wire_roundtrip, ty_wire_roundtrip, Option.bind_some, *]

def termPayloadCodec : Tokens.Codec Term where
  tokens := fun x => Tokens.term.tokens (termToWire x)
  parse := fun ts => do
    let (wire, rest) ← Tokens.term.parse ts
    let x ← termFromWire wire
    return (x, rest)
  bounded := fun x => Tokens.term.bounded (termToWire x)
  roundtrip := by
    intro x rest
    change (Tokens.term.parse (Tokens.term.tokens (termToWire x) ++ rest) >>= fun w =>
      termFromWire w.1 >>= fun x => some (x, w.2)) = _
    rw [Tokens.term.roundtrip]
    change (termFromWire (termToWire x) >>= fun x => some (x, rest)) = _
    rw [term_wire_roundtrip]
    rfl

def termCodec : Tokens.Codec Term := Tokens.tag 14 (by decide) termPayloadCodec
def encodeTerm (x : Term) : Nat := Tokens.encode termCodec x
def decodeTerm (n : Nat) : Option Term := Tokens.decode termCodec n
theorem decodeTerm_encode (x : Term) : decodeTerm (encodeTerm x) = some x :=
  Tokens.decode_encode termCodec x
theorem encodeTerm_injective {a b : Term} (h : encodeTerm a = encodeTerm b) : a = b :=
  Tokens.encode_injective termCodec h

def formulaToWire : Formula → Wire
  | .truth => .add (.var 0) .zero
  | .falsity => .add (.var 1) .zero
  | .eq a0 a1 => .add (.var 2) (.add (termToWire a0) (termToWire a1))
  | .conj a0 a1 => .add (.var 3) (.add (formulaToWire a0) (formulaToWire a1))
  | .imp a0 a1 => .add (.var 4) (.add (formulaToWire a0) (formulaToWire a1))
  | .all a0 a1 => .add (.var 5) (.add (tyToWire a0) (formulaToWire a1))
  | .ex a0 a1 => .add (.var 6) (.add (tyToWire a0) (formulaToWire a1))

def formulaFromWire : Wire → Option Formula
  | .add (.var 0) .zero => some (.truth)
  | .add (.var 1) .zero => some (.falsity)
  | .add (.var 2) (.add a0 a1) => do
      let a0 ← termFromWire a0
      let a1 ← termFromWire a1
      return .eq a0 a1
  | .add (.var 3) (.add a0 a1) => do
      let a0 ← formulaFromWire a0
      let a1 ← formulaFromWire a1
      return .conj a0 a1
  | .add (.var 4) (.add a0 a1) => do
      let a0 ← formulaFromWire a0
      let a1 ← formulaFromWire a1
      return .imp a0 a1
  | .add (.var 5) (.add a0 a1) => do
      let a0 ← tyFromWire a0
      let a1 ← formulaFromWire a1
      return .all a0 a1
  | .add (.var 6) (.add a0 a1) => do
      let a0 ← tyFromWire a0
      let a1 ← formulaFromWire a1
      return .ex a0 a1
  | _ => none

theorem formula_wire_roundtrip (x : Formula) : formulaFromWire (formulaToWire x) = some x := by
  induction x <;> simp only [formulaToWire, formulaFromWire, bool_wire_roundtrip, ty_wire_roundtrip, term_wire_roundtrip, Option.bind_some, *]

def formulaPayloadCodec : Tokens.Codec Formula where
  tokens := fun x => Tokens.term.tokens (formulaToWire x)
  parse := fun ts => do
    let (wire, rest) ← Tokens.term.parse ts
    let x ← formulaFromWire wire
    return (x, rest)
  bounded := fun x => Tokens.term.bounded (formulaToWire x)
  roundtrip := by
    intro x rest
    change (Tokens.term.parse (Tokens.term.tokens (formulaToWire x) ++ rest) >>= fun w =>
      formulaFromWire w.1 >>= fun x => some (x, w.2)) = _
    rw [Tokens.term.roundtrip]
    change (formulaFromWire (formulaToWire x) >>= fun x => some (x, rest)) = _
    rw [formula_wire_roundtrip]
    rfl

def formulaCodec : Tokens.Codec Formula := Tokens.tag 15 (by decide) formulaPayloadCodec
def encodeFormula (x : Formula) : Nat := Tokens.encode formulaCodec x
def decodeFormula (n : Nat) : Option Formula := Tokens.decode formulaCodec n
theorem decodeFormula_encode (x : Formula) : decodeFormula (encodeFormula x) = some x :=
  Tokens.decode_encode formulaCodec x
theorem encodeFormula_injective {a b : Formula} (h : encodeFormula a = encodeFormula b) : a = b :=
  Tokens.encode_injective formulaCodec h

/-- This is deliberately a syntax check, not proof acceptance. -/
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
