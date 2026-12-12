import Concise.NativeEqualityProblemInterpretation
import Concise.NativeEqualityCodecs

/-! Complete conditional equation propositions as checked reproductive members.
The actual numeric codes are decoded, checked, and interpreted in native
scalar sections. Admission remains the original datum's admission. -/
noncomputable section
namespace Concise.NativeEqualityProblemMembership
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeGeometryPacket NativeEqualityProblemCore NativeEqualityProblemSemantics
open NativeEqualityCodecs NativeEqualityProblemInterpretation

def StoredProblemHolds {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  ∃ n q p, t.content (.inr 0) = naturalSection compact n ∧
    t.content (.inr 1) = naturalSection compact q ∧
    decodeProblem n = some p ∧ checkCode q n = true ∧
    NativeProblem p (valuationView t)

def ReproductiveProblemHolds {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  (executionDatum compact).Reproduces t ∧ StoredProblemHolds t

def Member {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (p : Problem) : Prop :=
  checkCode q (encodeProblem p) = true ∧
    ReproductiveProblemHolds (packet s ρ q (encodeProblem p))

theorem stored_packet_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (p : Problem) : StoredProblemHolds (packet s ρ q (encodeProblem p)) ↔
      checkCode q (encodeProblem p) = true ∧ evalProblem p ρ := by
  constructor
  · rintro ⟨n, r, g, hn, hr, hg, hc, ht⟩
    have hn' : encodeProblem p = n := naturalSection_injective compact hn
    have hr' : q = r := naturalSection_injective compact hr
    subst n
    subst r
    rw [decodeProblem_encode] at hg
    cases Option.some.inj hg
    exact ⟨hc, (problem_packet_view p s ρ q _).1 ht⟩
  · rintro ⟨hc, ht⟩
    exact ⟨encodeProblem p, q, p, rfl, rfl, decodeProblem_encode p, hc,
      (problem_packet_view p s ρ q _).2 ht⟩

theorem accepted_sound {q : Nat} {p : Problem}
    (h : checkCode q (encodeProblem p) = true) : HoldsProblem p := by
  obtain ⟨c, _, hc⟩ := checkCode_problem h
  exact NativeEqualityProblemSemantics.check_sound c p hc

theorem stored_of_accepted {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (p : Problem) (h : checkCode q (encodeProblem p) = true) :
    StoredProblemHolds (packet s ρ q (encodeProblem p)) :=
  (stored_packet_iff s ρ q p).2 ⟨h, accepted_sound h ρ⟩

theorem member_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q : Nat) (p : Problem) : Member s ρ q p ↔
      (datum compact).Admissible s ∧ checkCode q (encodeProblem p) = true := by
  constructor
  · intro h
    exact ⟨(packet_admissible_iff s ρ q _).1
      (((executionDatum compact).admissible_iff_reproduces _).2 h.2.1), h.1⟩
  · rintro ⟨hs, hc⟩
    exact ⟨hc, ((executionDatum compact).admissible_iff_reproduces _).1
      ((packet_admissible_iff s ρ q _).2 hs), stored_of_accepted s ρ q p hc⟩

theorem member_sound {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Problem} (h : Member s ρ q p) : HoldsProblem p := accepted_sound h.1

theorem member_native {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Problem} (h : Member s ρ q p) :
    NativeProblem p (valuationView (packet s ρ q (encodeProblem p))) :=
  (problem_packet_view p s ρ q _).2 (member_sound h ρ)

theorem member_at {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Problem} (h : Member s ρ q p) (n : Nat) :
    Member ((datum compact).orbit n s) ρ q p :=
  (member_iff _ ρ q p).2
    ⟨(datum compact).orbit_admissible ((member_iff s ρ q p).1 h).1 n, h.1⟩

theorem member_history {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Problem} (h : Member s ρ q p) (n : Nat) :
    sourceView ((executionDatum compact).orbit n (packet s ρ q (encodeProblem p))) =
        (datum compact).orbit n s ∧
      (executionDatum compact).Event
        ((executionDatum compact).orbit n (packet s ρ q (encodeProblem p)))
        ((executionDatum compact).orbit (n + 1) (packet s ρ q (encodeProblem p))) ∧
      ReproductiveProblemHolds
        ((executionDatum compact).orbit n (packet s ρ q (encodeProblem p))) ∧
      (((executionDatum compact).orbit n (packet s ρ q (encodeProblem p))).content (.inr 0) =
        naturalSection compact (encodeProblem p)) ∧
      (((executionDatum compact).orbit n (packet s ρ q (encodeProblem p))).content (.inr 1) =
        naturalSection compact q) ∧
      (∀ j, ((executionDatum compact).orbit n (packet s ρ q (encodeProblem p))).content
        (.inr (j + 2)) = scalarSection compact (ρ j)) := by
  have hs := ((member_iff s ρ q p).1 h).1
  have hp := (packet_admissible_iff s ρ q (encodeProblem p)).2 hs
  refine ⟨?_, (executionDatum compact).orbit_event hp n, ?_, ?_, ?_, ?_⟩
  · rw [orbit_packet, sourceView_packet]
  · rw [orbit_packet]
    exact (member_at h n).2
  · rw [orbit_packet, formula_section]
  · rw [orbit_packet, proof_section]
  · intro j
    rw [orbit_packet, valuation_section]

theorem member_source_sections {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Problem} (_h : Member s ρ q p) (n j : Nat) :
    ((executionDatum compact).orbit n (packet s ρ q (encodeProblem p))).content (.inl j) =
      ((datum compact).orbit n s).content j := packet_source_history s ρ q _ n j

theorem member_four_returns {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} {p : Problem} (h : Member s ρ q p) :
    (executionDatum compact).orbit 4 (packet s ρ q (encodeProblem p)) =
      packet s ρ q (encodeProblem p) :=
  packet_four_returns s ((member_iff s ρ q p).1 h).1 ρ q _

theorem member_exists_of_source {compact : Bool}
    (hs : ∃ s : (datum compact).State, (datum compact).Admissible s)
    (ρ : Nat → ℂ) (q : Nat) (p : Problem) (h : checkCode q (encodeProblem p) = true) :
    ∃ s : (datum compact).State, Member s ρ q p := by
  obtain ⟨s, hs⟩ := hs
  exact ⟨s, (member_iff s ρ q p).2 ⟨hs, h⟩⟩

theorem member_exists (compact : Bool) (ρ : Nat → ℂ) (q : Nat) (p : Problem)
    (h : checkCode q (encodeProblem p) = true) :
    ∃ s : (datum compact).State, Member s ρ q p :=
  member_exists_of_source (datum compact).nonempty ρ q p h

end Concise.NativeEqualityProblemMembership
