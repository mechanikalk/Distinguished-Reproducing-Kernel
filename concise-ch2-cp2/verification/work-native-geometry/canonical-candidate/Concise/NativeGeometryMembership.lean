import Concise.NativeGeometryInterpretation
import Concise.NativeGeometryCodecs
import Concise.NativeGeometrySemantics

/-! Checked full geometric formulas as members of the existing reproductive
solution. Actual formula and proof codes are stored as native numeral sections;
arbitrary scalar valuations and all original source sections remain present.
Acceptance supplies native truth, rather than accepting a theorem-name oracle. -/
noncomputable section
namespace Concise.NativeGeometryMembership
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeGeometryCore NativeGeometryCodecs NativeGeometryPacket NativeGeometrySemantics

/-- Decode and check the actual code sections before interpreting the whole
geometric formula in the actual shifted scalar register state. -/
def StoredGeometryHolds {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  ∃ n q f, t.content (.inr 0) = naturalSection compact n ∧
    t.content (.inr 1) = naturalSection compact q ∧
    decodeFormula n = some f ∧ checkCode q n = true ∧
    NativeGeometryInterpretation.NativeFormula (valuationView t) f

def ReproductiveGeometryHolds {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  (executionDatum compact).Reproduces t ∧ StoredGeometryHolds t

def Member {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (f : Formula) : Prop :=
  checkCode q (encodeFormula f) = true ∧
    ReproductiveGeometryHolds (packet s ρ q (encodeFormula f))

theorem stored_packet_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (f : Formula) : StoredGeometryHolds (packet s ρ q (encodeFormula f)) ↔
      checkCode q (encodeFormula f) = true ∧ evalFormula ρ f := by
  constructor
  · rintro ⟨n, r, g, hn, hr, hg, hc, ht⟩
    have hn' : encodeFormula f = n := naturalSection_injective compact hn
    have hr' : q = r := naturalSection_injective compact hr
    subst n
    subst r
    rw [decodeFormula_encode] at hg
    cases Option.some.inj hg
    exact ⟨hc, (NativeGeometryInterpretation.formula_packet_view s ρ q _ f).1 ht⟩
  · rintro ⟨hc, ht⟩
    exact ⟨encodeFormula f, q, f, rfl, rfl, decodeFormula_encode f, hc,
      (NativeGeometryInterpretation.formula_packet_view s ρ q _ f).2 ht⟩

theorem accepted_sound {q : Nat} {f : Formula}
    (h : checkCode q (encodeFormula f) = true) : Holds f := by
  obtain ⟨p, _, hp⟩ := checkCode_formula h
  exact NativeGeometrySemantics.check_sound p f hp

theorem stored_of_accepted {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (f : Formula) (h : checkCode q (encodeFormula f) = true) :
    StoredGeometryHolds (packet s ρ q (encodeFormula f)) :=
  (stored_packet_iff s ρ q f).2 ⟨h, accepted_sound h ρ⟩

/-- The same source admission suffices, with no separate geometric-truth input. -/
theorem member_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (f : Formula) : Member s ρ q f ↔
      (datum compact).Admissible s ∧ checkCode q (encodeFormula f) = true := by
  constructor
  · intro h
    exact ⟨(packet_admissible_iff s ρ q _).1
      (((executionDatum compact).admissible_iff_reproduces _).2 h.2.1), h.1⟩
  · rintro ⟨hs, hc⟩
    exact ⟨hc, ((executionDatum compact).admissible_iff_reproduces _).1
      ((packet_admissible_iff s ρ q _).2 hs), stored_of_accepted s ρ q f hc⟩

theorem member_sound {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {f : Formula} (h : Member s ρ q f) : Holds f := accepted_sound h.1

theorem member_native {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {f : Formula} (h : Member s ρ q f) :
    NativeGeometryInterpretation.NativeFormula
      (valuationView (packet s ρ q (encodeFormula f))) f :=
  (NativeGeometryInterpretation.formula_packet_view s ρ q _ f).2 (member_sound h ρ)

theorem member_at {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {f : Formula} (h : Member s ρ q f) (n : Nat) :
    Member ((datum compact).orbit n s) ρ q f :=
  (member_iff _ ρ q f).2
    ⟨(datum compact).orbit_admissible ((member_iff s ρ q f).1 h).1 n, h.1⟩

theorem member_history {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {f : Formula} (h : Member s ρ q f) (n : Nat) :
    sourceView ((executionDatum compact).orbit n (packet s ρ q (encodeFormula f))) =
        (datum compact).orbit n s ∧
      (executionDatum compact).Event
        ((executionDatum compact).orbit n (packet s ρ q (encodeFormula f)))
        ((executionDatum compact).orbit (n + 1) (packet s ρ q (encodeFormula f))) ∧
      ReproductiveGeometryHolds
        ((executionDatum compact).orbit n (packet s ρ q (encodeFormula f))) ∧
      (((executionDatum compact).orbit n (packet s ρ q (encodeFormula f))).content (.inr 0) =
        naturalSection compact (encodeFormula f)) ∧
      (((executionDatum compact).orbit n (packet s ρ q (encodeFormula f))).content (.inr 1) =
        naturalSection compact q) ∧
      (∀ j, ((executionDatum compact).orbit n (packet s ρ q (encodeFormula f))).content
        (.inr (j + 2)) = scalarSection compact (ρ j)) := by
  have hs := ((member_iff s ρ q f).1 h).1
  have hp := (packet_admissible_iff s ρ q (encodeFormula f)).2 hs
  refine ⟨?_, (executionDatum compact).orbit_event hp n, ?_, ?_, ?_, ?_⟩
  · rw [orbit_packet, sourceView_packet]
  · rw [orbit_packet]
    exact (member_at h n).2
  · rw [orbit_packet, formula_section]
  · rw [orbit_packet, proof_section]
  · intro j
    rw [orbit_packet, valuation_section]

theorem member_source_sections {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {f : Formula} (_h : Member s ρ q f) (n j : Nat) :
    ((executionDatum compact).orbit n (packet s ρ q (encodeFormula f))).content (.inl j) =
      ((datum compact).orbit n s).content j := packet_source_history s ρ q _ n j

theorem member_four_returns {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {f : Formula} (h : Member s ρ q f) :
    (executionDatum compact).orbit 4 (packet s ρ q (encodeFormula f)) =
      packet s ρ q (encodeFormula f) :=
  packet_four_returns s ((member_iff s ρ q f).1 h).1 ρ q _

theorem member_exists (compact : Bool) (ρ : Nat → ℂ) (q : Nat) (f : Formula)
    (h : checkCode q (encodeFormula f) = true) :
    ∃ s : (datum compact).State, Member s ρ q f := by
  obtain ⟨s, hs⟩ := (datum compact).nonempty
  exact ⟨s, (member_iff s ρ q f).2 ⟨hs, h⟩⟩

end Concise.NativeGeometryMembership
