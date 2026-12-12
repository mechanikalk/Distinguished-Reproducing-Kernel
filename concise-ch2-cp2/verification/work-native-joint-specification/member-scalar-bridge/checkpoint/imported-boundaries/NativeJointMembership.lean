import NativeJointSectionInterpretation
import NativeJointRuleCodecs
import NativeJointBooleanProofCodecs

/-! Arbitrary checked typed formulas as members of the original reproductive
execution. Both actual numeral headers decode; mathematical truth follows from
the Boolean checker and explicit scalar-section interpretation. Every source
section and scalar register is preserved. Source admission remains explicit. -/
noncomputable section
namespace Concise.NativeJointMembership
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeGeometryPacket NativeJointSyntax NativeJointCodecs
open NativeJointSectionInterpretation

abbrev checkCode : Nat → Nat → Bool :=
  NativeJointBooleanProofCodecs.rawCheck NativeJointRuleCodecs.finiteCombinedCodec inferRule

def StoredFormulaHolds {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  ∃ n q p, t.content (.inr 0) = naturalSection compact n ∧
    t.content (.inr 1) = naturalSection compact q ∧
    decodeFormula n = some p ∧ checkCode q n = true ∧
    NativeHolds compact Nat p

def ReproductiveFormulaHolds {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  (executionDatum compact).Reproduces t ∧ StoredFormulaHolds t

def Member {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (p : Formula) : Prop :=
  checkCode q (encodeFormula p) = true ∧
    ReproductiveFormulaHolds (packet s ρ q (encodeFormula p))

theorem stored_packet_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (p : Formula) : StoredFormulaHolds (packet s ρ q (encodeFormula p)) ↔
      checkCode q (encodeFormula p) = true ∧ NativeHolds compact Nat p := by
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
    (h : checkCode q (encodeFormula p) = true) : NativeHolds compact Nat p := by
  obtain ⟨proof, formula, _, hf, hc⟩ :=
    NativeJointBooleanProofCodecs.rawCheck_decoded
      NativeJointRuleCodecs.finiteCombinedCodec inferRule q (encodeFormula p) h
  rw [decodeFormula_encode] at hf
  cases Option.some.inj hf
  exact NativeJointBooleanChecker.check_sound (ops compact) (rules_sound compact Nat)
    proof p hc

theorem stored_of_accepted {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (p : Formula) (h : checkCode q (encodeFormula p) = true) :
    StoredFormulaHolds (packet s ρ q (encodeFormula p)) :=
  (stored_packet_iff s ρ q p).2 ⟨h, accepted_sound compact h⟩

theorem member_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (p : Formula) : Member s ρ q p ↔
      (datum compact).Admissible s ∧ checkCode q (encodeFormula p) = true := by
  constructor
  · intro h
    exact ⟨(packet_admissible_iff s ρ q _).1
      (((executionDatum compact).admissible_iff_reproduces _).2 h.2.1), h.1⟩
  · rintro ⟨hs, hc⟩
    exact ⟨hc, ((executionDatum compact).admissible_iff_reproduces _).1
      ((packet_admissible_iff s ρ q _).2 hs), stored_of_accepted s ρ q p hc⟩

theorem member_native {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Formula} (h : Member s ρ q p) : NativeHolds compact Nat p :=
  accepted_sound compact h.1

theorem member_at {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Formula} (h : Member s ρ q p) (n : Nat) :
    Member ((datum compact).orbit n s) ρ q p :=
  (member_iff _ ρ q p).2
    ⟨(datum compact).orbit_admissible ((member_iff s ρ q p).1 h).1 n, h.1⟩

theorem member_history {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Formula} (h : Member s ρ q p) (n : Nat) :
    sourceView ((executionDatum compact).orbit n (packet s ρ q (encodeFormula p))) =
        (datum compact).orbit n s ∧
      (executionDatum compact).Event
        ((executionDatum compact).orbit n (packet s ρ q (encodeFormula p)))
        ((executionDatum compact).orbit (n + 1) (packet s ρ q (encodeFormula p))) ∧
      ReproductiveFormulaHolds
        ((executionDatum compact).orbit n (packet s ρ q (encodeFormula p))) ∧
      (((executionDatum compact).orbit n (packet s ρ q (encodeFormula p))).content (.inr 0) =
        naturalSection compact (encodeFormula p)) ∧
      (((executionDatum compact).orbit n (packet s ρ q (encodeFormula p))).content (.inr 1) =
        naturalSection compact q) ∧
      (∀ j, ((executionDatum compact).orbit n (packet s ρ q (encodeFormula p))).content
        (.inr (j + 2)) = scalarSection compact (ρ j)) := by
  have hs := ((member_iff s ρ q p).1 h).1
  have hp := (packet_admissible_iff s ρ q (encodeFormula p)).2 hs
  refine ⟨?_, (executionDatum compact).orbit_event hp n, ?_, ?_, ?_, ?_⟩
  · rw [orbit_packet, sourceView_packet]
  · rw [orbit_packet]
    exact (member_at h n).2
  · rw [orbit_packet, formula_section]
  · rw [orbit_packet, proof_section]
  · intro j
    rw [orbit_packet, valuation_section]

theorem member_source_sections {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Formula} (_h : Member s ρ q p) (n j : Nat) :
    ((executionDatum compact).orbit n (packet s ρ q (encodeFormula p))).content (.inl j) =
      ((datum compact).orbit n s).content j := packet_source_history s ρ q _ n j

theorem member_four_returns {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Formula} (h : Member s ρ q p) :
    (executionDatum compact).orbit 4 (packet s ρ q (encodeFormula p)) =
      packet s ρ q (encodeFormula p) :=
  packet_four_returns s ((member_iff s ρ q p).1 h).1 ρ q _

theorem member_exists_of_source {compact : Bool}
    (hs : ∃ s : (datum compact).State, (datum compact).Admissible s)
    (ρ : Nat → ℂ) (q : Nat) (p : Formula) (h : checkCode q (encodeFormula p) = true) :
    ∃ s : (datum compact).State, Member s ρ q p := by
  obtain ⟨s, hs⟩ := hs
  exact ⟨s, (member_iff s ρ q p).2 ⟨hs, h⟩⟩

end Concise.NativeJointMembership
