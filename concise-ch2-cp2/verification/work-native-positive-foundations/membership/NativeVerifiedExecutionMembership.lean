import NativeJointMembership

/-! A proof-checked verification interface on the original execution datum.
Only the formula/proof predicate is parameterized; the packet, source state,
successor, orbit and content cells are unchanged. A checker instance must carry
an actual soundness proof, and the old checker is recovered definitionally. -/
noncomputable section
namespace Concise.NativeVerifiedExecutionMembership
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeGeometryPacket NativeJointSyntax NativeJointCodecs
open NativeJointSectionInterpretation

structure VerifiedChecker where
  check : Nat → Nat → Bool
  sound : ∀ (compact : Bool) {q : Nat} {p : Formula},
    check q (encodeFormula p) = true → NativeHolds compact Nat p

variable (C : VerifiedChecker)
abbrev checkCode : Nat → Nat → Bool := C.check

def StoredFormulaHolds {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  ∃ n q p, t.content (.inr 0) = naturalSection compact n ∧
    t.content (.inr 1) = naturalSection compact q ∧
    decodeFormula n = some p ∧ checkCode C q n = true ∧
    NativeHolds compact Nat p

def ReproductiveFormulaHolds {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  (executionDatum compact).Reproduces t ∧ StoredFormulaHolds C t

def Member {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (p : Formula) : Prop :=
  checkCode C q (encodeFormula p) = true ∧
    ReproductiveFormulaHolds C (packet s ρ q (encodeFormula p))

theorem stored_packet_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (p : Formula) : StoredFormulaHolds C (packet s ρ q (encodeFormula p)) ↔
      checkCode C q (encodeFormula p) = true ∧ NativeHolds compact Nat p := by
  constructor
  · rintro ⟨n, r, g, hn, hr, hg, hc, ht⟩
    have hn' : encodeFormula p = n := naturalSection_injective compact hn
    have hr' : q = r := naturalSection_injective compact hr
    subst n
    subst r
    rw [decodeFormula_encode] at hg
    cases Option.some.inj hg
    exact ⟨hc, ht⟩
  · rintro ⟨hc, ht⟩
    exact ⟨encodeFormula p, q, p, rfl, rfl, decodeFormula_encode p, hc,
      ht⟩

theorem accepted_sound (compact : Bool) {q : Nat} {p : Formula}
    (h : checkCode C q (encodeFormula p) = true) : NativeHolds compact Nat p :=
  C.sound compact h

theorem stored_of_accepted {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (p : Formula) (h : checkCode C q (encodeFormula p) = true) :
    StoredFormulaHolds C (packet s ρ q (encodeFormula p)) :=
  (stored_packet_iff C s ρ q p).2 ⟨h, accepted_sound C compact h⟩

theorem member_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (p : Formula) : Member C s ρ q p ↔
      (datum compact).Admissible s ∧ checkCode C q (encodeFormula p) = true := by
  constructor
  · intro h
    exact ⟨(packet_admissible_iff s ρ q _).1
      (((executionDatum compact).admissible_iff_reproduces _).2 h.2.1), h.1⟩
  · rintro ⟨hs, hc⟩
    exact ⟨hc, ((executionDatum compact).admissible_iff_reproduces _).1
      ((packet_admissible_iff s ρ q _).2 hs), stored_of_accepted C s ρ q p hc⟩

theorem member_native {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Formula} (h : Member C s ρ q p) : NativeHolds compact Nat p :=
  accepted_sound C compact h.1

theorem member_at {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Formula} (h : Member C s ρ q p) (n : Nat) :
    Member C ((datum compact).orbit n s) ρ q p :=
  (member_iff C _ ρ q p).2
    ⟨(datum compact).orbit_admissible ((member_iff C s ρ q p).1 h).1 n, h.1⟩

theorem member_history {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Formula} (h : Member C s ρ q p) (n : Nat) :
    sourceView ((executionDatum compact).orbit n (packet s ρ q (encodeFormula p))) =
        (datum compact).orbit n s ∧
      (executionDatum compact).Event
        ((executionDatum compact).orbit n (packet s ρ q (encodeFormula p)))
        ((executionDatum compact).orbit (n + 1) (packet s ρ q (encodeFormula p))) ∧
      ReproductiveFormulaHolds C
        ((executionDatum compact).orbit n (packet s ρ q (encodeFormula p))) ∧
      (((executionDatum compact).orbit n (packet s ρ q (encodeFormula p))).content (.inr 0) =
        naturalSection compact (encodeFormula p)) ∧
      (((executionDatum compact).orbit n (packet s ρ q (encodeFormula p))).content (.inr 1) =
        naturalSection compact q) ∧
      (∀ j, ((executionDatum compact).orbit n (packet s ρ q (encodeFormula p))).content
        (.inr (j + 2)) = scalarSection compact (ρ j)) := by
  have hs := ((member_iff C s ρ q p).1 h).1
  have hp := (packet_admissible_iff s ρ q (encodeFormula p)).2 hs
  refine ⟨?_, (executionDatum compact).orbit_event hp n, ?_, ?_, ?_, ?_⟩
  · rw [orbit_packet, sourceView_packet]
  · rw [orbit_packet]
    exact (member_at C h n).2
  · rw [orbit_packet, formula_section]
  · rw [orbit_packet, proof_section]
  · intro j
    rw [orbit_packet, valuation_section]

theorem member_source_sections {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Formula} (_h : Member C s ρ q p) (n j : Nat) :
    ((executionDatum compact).orbit n (packet s ρ q (encodeFormula p))).content (.inl j) =
      ((datum compact).orbit n s).content j := packet_source_history s ρ q _ n j

theorem member_four_returns {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Formula} (h : Member C s ρ q p) :
    (executionDatum compact).orbit 4 (packet s ρ q (encodeFormula p)) =
      packet s ρ q (encodeFormula p) :=
  packet_four_returns s ((member_iff C s ρ q p).1 h).1 ρ q _

theorem member_exists_of_source {compact : Bool}
    (hs : ∃ s : (datum compact).State, (datum compact).Admissible s)
    (ρ : Nat → ℂ) (q : Nat) (p : Formula) (h : checkCode C q (encodeFormula p) = true) :
    ∃ s : (datum compact).State, Member C s ρ q p := by
  obtain ⟨s, hs⟩ := hs
  exact ⟨s, (member_iff C s ρ q p).2 ⟨hs, h⟩⟩

/-- A typed Boolean proof checker with proved rule semantics gives a verified
checker for the unchanged original scalar-section interpretation. -/
def fromRules {RuleCode : Type} (codec : NativeJointExtendedCodecs.RuleCodec RuleCode)
    (infer : NativeJointExtensible.RuleInference RuleCode)
    (hsound : ∀ (compact : Bool) (Index : Type),
      NativeJointExtensible.RuleSound (Index := Index) (ops compact) infer) : VerifiedChecker where
  check := NativeJointBooleanProofCodecs.rawCheck codec infer
  sound := by
    intro compact q p h
    obtain ⟨proof, formula, _, hf, hc⟩ :=
      NativeJointBooleanProofCodecs.rawCheck_decoded codec infer q (encodeFormula p) h
    rw [decodeFormula_encode] at hf
    cases Option.some.inj hf
    exact NativeJointBooleanChecker.check_sound (ops compact) (hsound compact Nat) proof p hc

def legacyChecker : VerifiedChecker where
  check := NativeJointMembership.checkCode
  sound := by
    intro compact q p h
    exact NativeJointMembership.accepted_sound compact h

/-- The existing fixed-checker membership is recovered without changing its
meaning or execution datum. Stronger checker instances are named separately. -/
theorem legacy_member_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (p : Formula) :
    Member legacyChecker s ρ q p ↔ NativeJointMembership.Member s ρ q p := Iff.rfl

end Concise.NativeVerifiedExecutionMembership
