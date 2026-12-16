import NativeClosureProof

/-! Two distinct tags separate closure questions from derivations. The rule
table is fixed by the checker, and both inputs must be complete payloads. -/
set_option genInjectivity false
namespace Concise.NativeClosureProof
open NativeUniquePairCodecs.Tokens (Codec pair list index tag encode decode decode_encode
  decode_suffix encode_injective)
open NativeGeometryCodecs (DigitsBounded pack unpack_pack)

def questionWire : Codec Question := tag 12 (by decide) (pair (list index) (list index))
def proofWire : Codec Proof := tag 13 (by decide) (list index)
def encodeQuestion (q : Question) : Nat := encode questionWire q
def encodeProof (p : Proof) : Nat := encode proofWire p

theorem question_injective {q q' : Question} (h : encodeQuestion q=encodeQuestion q') : q=q' :=
  encode_injective questionWire h

theorem proof_injective {p p' : Proof} (h : encodeProof p=encodeProof p') : p=p' :=
  encode_injective proofWire h

def raw (T : Table) (q p : Nat) : Bool :=
  match decode questionWire q, decode proofWire p with
  | some a, some b => complete T a b
  | _, _ => false

theorem raw_encode (T : Table) (q : Question) (p : Proof) :
    raw T (encodeQuestion q) (encodeProof p)=complete T q p := by
  unfold raw encodeQuestion encodeProof
  rw [decode_encode,decode_encode]

theorem raw_iff (T : Table) (q p : Nat) : raw T q p=true ↔ ∃ a b,
    decode questionWire q=some a ∧ decode proofWire p=some b ∧ complete T a b=true := by
  unfold raw
  cases decode questionWire q <;> cases decode proofWire p <;> simp

/-- Even when the proof number is arbitrary, acceptance identifies the
conclusions of this specific question with the least closed extension. -/
theorem raw_least {T : Table} {q : Question} {p : Nat}
    (h : raw T (encodeQuestion q) p=true) (i : Nat) :
    i ∈ q.2 ↔ ∀ V, Models V T → Holds V q.1 → V i := by
  obtain ⟨a,b,ha,_,hc⟩ := (raw_iff _ _ _).mp h
  rw [encodeQuestion,decode_encode] at ha
  cases Option.some.inj ha
  exact least hc i

theorem malformed_question (T : Table) (q p : Nat) (h : decode questionWire q=none) :
    raw T q p=false := by
  unfold raw
  rw [h]
  cases decode proofWire p <;> rfl

theorem malformed_proof (T : Table) (q p : Nat) (h : decode proofWire p=none) :
    raw T q p=false := by
  unfold raw
  rw [h]
  cases decode questionWire q <;> rfl

/-- Truncation immediately after either tag leaves the length field missing. -/
theorem truncated_rejected (T : Table) (q p : Nat) :
    raw T (pack [12]) p=false ∧ raw T q (pack [13])=false :=
  ⟨malformed_question _ _ _ rfl, malformed_proof _ _ _ rfl⟩

theorem proof_as_question (T : Table) (b : Proof) (p : Nat) :
    raw T (encodeProof b) p=false := by
  apply malformed_question
  unfold decode encodeProof encode
  rw [unpack_pack _ (proofWire.bounded b)]
  rfl

theorem question_as_proof (T : Table) (q : Nat) (a : Question) :
    raw T q (encodeQuestion a)=false := by
  apply malformed_proof
  unfold decode encodeQuestion encode
  rw [unpack_pack _ (questionWire.bounded a)]
  rfl

theorem question_suffix (T : Table) (a : Question) (p : Nat) (ds : List Nat)
    (hb : DigitsBounded ds) (hn : ds ≠ []) :
    raw T (pack (questionWire.tokens a ++ ds)) p=false :=
  malformed_question _ _ _ (decode_suffix questionWire a ds hb hn)

theorem proof_suffix (T : Table) (q : Nat) (b : Proof) (ds : List Nat)
    (hb : DigitsBounded ds) (hn : ds ≠ []) :
    raw T q (pack (proofWire.tokens b ++ ds))=false :=
  malformed_proof _ _ _ (decode_suffix proofWire b ds hb hn)

end Concise.NativeClosureProof
