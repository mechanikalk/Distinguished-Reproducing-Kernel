import Concise.NativeGeometryCodecs
import Concise.NativeUniquePairCore

/-! Exact numeral codes for generic scalar two-witness problems and their
certificates. List lengths and indices are arbitrary naturals. Each field is
serialized completely; raw checking decodes both complete objects before
running the generic checker. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeUniquePairCodecs
open NativeGeometryCore
namespace Tokens
open NativeGeometryCodecs

/-- A prefix parser with an exact suffix-preserving encoding law. -/
structure Codec (α : Type) where
  tokens : α → List Nat
  parse : List Nat → Option (α × List Nat)
  bounded : ∀ a, DigitsBounded (tokens a)
  roundtrip : ∀ a rest, parse (tokens a ++ rest) = some (a, rest)

def index : Codec Nat where
  tokens := indexTokens
  parse := parseIndex
  bounded := indexTokens_bounded
  roundtrip := parseIndex_tokens

def term : Codec Term where
  tokens := termTokens
  parse := fun ts => parseTerm ts.length ts
  bounded := termTokens_bounded
  roundtrip := by
    intro t rest
    exact parseTerm_tokens t _ rest (by
      rw [length_append]
      exact Nat.le_add_right _ _)

def pair (a : Codec α) (b : Codec β) : Codec (α × β) where
  tokens := fun x => a.tokens x.1 ++ b.tokens x.2
  parse := fun ts => do
    let (x, ts) ← a.parse ts
    let (y, ts) ← b.parse ts
    return ((x, y), ts)
  bounded := fun x => bounded_append _ _ (a.bounded x.1) (b.bounded x.2)
  roundtrip := by
    intro ⟨x, y⟩ rest
    change (a.parse ((a.tokens x ++ b.tokens y) ++ rest) >>= fun av =>
      b.parse av.2 >>= fun bv => some ((av.1, bv.1), bv.2)) = _
    rw [append_assoc, a.roundtrip]
    change (b.parse (b.tokens y ++ rest) >>= fun bv => some ((x, bv.1), bv.2)) = _
    rw [b.roundtrip]
    rfl

def listBody (tokens : α → List Nat) : List α → List Nat
  | [] => []
  | x :: xs => tokens x ++ listBody tokens xs

def parseMany (parse : List Nat → Option (α × List Nat)) :
    Nat → List Nat → Option (List α × List Nat)
  | 0, ts => some ([], ts)
  | n + 1, ts => do
    let (x, ts) ← parse ts
    let (xs, ts) ← parseMany parse n ts
    return (x :: xs, ts)

theorem listBody_bounded (c : Codec α) (xs : List α) :
    DigitsBounded (listBody c.tokens xs) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih => exact bounded_append _ _ (c.bounded x) ih

theorem parseMany_listBody (c : Codec α) (xs : List α) (rest : List Nat) :
    parseMany c.parse xs.length (listBody c.tokens xs ++ rest) = some (xs, rest) := by
  induction xs generalizing rest with
  | nil => rfl
  | cons x xs ih =>
    change (c.parse ((c.tokens x ++ listBody c.tokens xs) ++ rest) >>= fun v =>
      parseMany c.parse xs.length v.2 >>= fun vs => some (v.1 :: vs.1, vs.2)) = _
    rw [append_assoc, c.roundtrip]
    change (parseMany c.parse xs.length (listBody c.tokens xs ++ rest) >>=
      fun vs => some (x :: vs.1, vs.2)) = _
    rw [ih]
    rfl

def list (c : Codec α) : Codec (List α) where
  tokens := fun xs => indexTokens xs.length ++ listBody c.tokens xs
  parse := fun ts => do
    let (n, ts) ← parseIndex ts
    parseMany c.parse n ts
  bounded := fun xs => bounded_append _ _ (indexTokens_bounded xs.length) (listBody_bounded c xs)
  roundtrip := by
    intro xs rest
    change (parseIndex ((indexTokens xs.length ++ listBody c.tokens xs) ++ rest) >>=
      fun v => parseMany c.parse v.1 v.2) = _
    rw [append_assoc, parseIndex_tokens]
    change parseMany c.parse xs.length (listBody c.tokens xs ++ rest) = _
    exact parseMany_listBody c xs rest

/-- Transfer a complete wire codec through a concrete left-inverse conversion. -/
def map (c : Codec α) (encode : β → α) (decode : α → β)
    (inverse : ∀ x, decode (encode x) = x) : Codec β where
  tokens := fun x => c.tokens (encode x)
  parse := fun ts => do
    let (x, rest) ← c.parse ts
    return (decode x, rest)
  bounded := fun x => c.bounded (encode x)
  roundtrip := by
    intro x rest
    change (c.parse (c.tokens (encode x) ++ rest) >>= fun v => some (decode v.1, v.2)) = _
    rw [c.roundtrip]
    change some (decode (encode x), rest) = _
    rw [inverse]

def tag (n : Nat) (hn : n < 15) (c : Codec α) : Codec α where
  tokens := fun x => n :: c.tokens x
  parse := fun ts => match ts with
    | [] => none
    | d :: rest => if d = n then c.parse rest else none
  bounded := fun x => ⟨hn, c.bounded x⟩
  roundtrip := by
    intro x rest
    change (if n = n then c.parse (c.tokens x ++ rest) else none) = _
    rw [if_pos rfl]
    exact c.roundtrip x rest

def encode (c : Codec α) (x : α) : Nat := pack (c.tokens x)

def decode (c : Codec α) (n : Nat) : Option α := do
  let ts ← unpack n
  finish (c.parse ts)

theorem decode_encode (c : Codec α) (x : α) : decode c (encode c x) = some x := by
  unfold decode encode
  rw [unpack_pack _ (c.bounded x)]
  change finish (c.parse (c.tokens x)) = some x
  have h := c.roundtrip x []
  rw [append_nil] at h
  rw [h]
  rfl

/-- A valid complete payload followed by any nonempty bounded suffix is rejected. -/
theorem decode_suffix (c : Codec α) (x : α) (suffix : List Nat)
    (hb : DigitsBounded suffix) (hn : suffix ≠ []) :
    decode c (pack (c.tokens x ++ suffix)) = none := by
  unfold decode
  rw [unpack_pack _ (bounded_append _ _ (c.bounded x) hb)]
  change finish (c.parse (c.tokens x ++ suffix)) = none
  rw [c.roundtrip]
  cases suffix with
  | nil => exact False.elim (hn rfl)
  | cons d ds => rfl

theorem encode_injective (c : Codec α) {x y : α} (h : encode c x = encode c y) : x = y := by
  have he := congrArg (decode c) h
  rw [decode_encode, decode_encode] at he
  exact Option.some.inj he

end Tokens

open NativeUniquePairCore

abbrev Equation := NativeIdealCore.Equation
abbrev ProblemWire := List Nat × (Nat × (Nat × (List Term × (List Equation × List Equation))))
abbrev CertificateWire := Term × (Term × (List (List Term) × (List Term × List Term)))

def problemToWire (p : Problem) : ProblemWire :=
  (p.parameters, p.leftIndex, p.rightIndex, p.guards, p.premises, p.equations)

def problemFromWire (w : ProblemWire) : Problem where
  parameters := w.1
  leftIndex := w.2.1
  rightIndex := w.2.2.1
  guards := w.2.2.2.1
  premises := w.2.2.2.2.1
  equations := w.2.2.2.2.2

theorem problem_wire_roundtrip (p : Problem) : problemFromWire (problemToWire p) = p := by
  cases p
  rfl

def certificateToWire (c : Certificate) : CertificateWire :=
  (c.leftWitness, c.rightWitness, c.existence, c.uniqueLeft, c.uniqueRight)

def certificateFromWire (w : CertificateWire) : Certificate where
  leftWitness := w.1
  rightWitness := w.2.1
  existence := w.2.2.1
  uniqueLeft := w.2.2.2.1
  uniqueRight := w.2.2.2.2

theorem certificate_wire_roundtrip (c : Certificate) :
    certificateFromWire (certificateToWire c) = c := by
  cases c
  rfl

def equationCodec : Tokens.Codec Equation := Tokens.pair Tokens.term Tokens.term

def problemWireCodec : Tokens.Codec ProblemWire :=
  Tokens.pair (Tokens.list Tokens.index)
    (Tokens.pair Tokens.index
      (Tokens.pair Tokens.index
        (Tokens.pair (Tokens.list Tokens.term)
          (Tokens.pair (Tokens.list equationCodec) (Tokens.list equationCodec)))))

def certificateWireCodec : Tokens.Codec CertificateWire :=
  Tokens.pair Tokens.term
    (Tokens.pair Tokens.term
      (Tokens.pair (Tokens.list (Tokens.list Tokens.term))
        (Tokens.pair (Tokens.list Tokens.term) (Tokens.list Tokens.term))))

def problemCodec : Tokens.Codec Problem :=
  Tokens.tag 8 (by decide)
    (Tokens.map problemWireCodec problemToWire problemFromWire problem_wire_roundtrip)

def certificateCodec : Tokens.Codec Certificate :=
  Tokens.tag 9 (by decide)
    (Tokens.map certificateWireCodec certificateToWire certificateFromWire certificate_wire_roundtrip)

def encodeProblem (p : Problem) : Nat := Tokens.encode problemCodec p
def encodeCertificate (c : Certificate) : Nat := Tokens.encode certificateCodec c
def decodeProblem (n : Nat) : Option Problem := Tokens.decode problemCodec n
def decodeCertificate (n : Nat) : Option Certificate := Tokens.decode certificateCodec n

theorem decodeProblem_encode (p : Problem) : decodeProblem (encodeProblem p) = some p :=
  Tokens.decode_encode problemCodec p

theorem decodeCertificate_encode (c : Certificate) :
    decodeCertificate (encodeCertificate c) = some c := Tokens.decode_encode certificateCodec c

theorem encodeProblem_injective {p q : Problem} (h : encodeProblem p = encodeProblem q) : p = q :=
  Tokens.encode_injective problemCodec h

theorem encodeCertificate_injective {c d : Certificate}
    (h : encodeCertificate c = encodeCertificate d) : c = d :=
  Tokens.encode_injective certificateCodec h

/-- Both raw natural numbers are decoded in full before the generic checker runs. -/
def checkCode (certificateCode problemCode : Nat) : Bool :=
  match decodeCertificate certificateCode, decodeProblem problemCode with
  | some c, some p => NativeUniquePairCore.check c p
  | _, _ => false

theorem checkCode_encoded (c : Certificate) (p : Problem) :
    checkCode (encodeCertificate c) (encodeProblem p) = NativeUniquePairCore.check c p := by
  unfold checkCode
  rw [decodeCertificate_encode, decodeProblem_encode]

theorem checkCode_decoded {q n : Nat} (h : checkCode q n = true) :
    ∃ c p, decodeCertificate q = some c ∧ decodeProblem n = some p ∧
      NativeUniquePairCore.check c p = true := by
  cases hc : decodeCertificate q with
  | none =>
    unfold checkCode at h
    rw [hc] at h
    cases hp : decodeProblem n <;> rw [hp] at h <;> cases h
  | some c =>
    cases hp : decodeProblem n with
    | none =>
      unfold checkCode at h
      rw [hc, hp] at h
      cases h
    | some p =>
      refine ⟨c, p, rfl, rfl, ?_⟩
      unfold checkCode at h
      rw [hc, hp] at h
      exact h

theorem checkCode_problem {q : Nat} {p : Problem}
    (h : checkCode q (encodeProblem p) = true) :
    ∃ c, decodeCertificate q = some c ∧ NativeUniquePairCore.check c p = true := by
  obtain ⟨c, p', hc, hp, hcheck⟩ := checkCode_decoded h
  rw [decodeProblem_encode] at hp
  cases Option.some.inj hp
  exact ⟨c, hc, hcheck⟩

end Concise.NativeUniquePairCodecs
