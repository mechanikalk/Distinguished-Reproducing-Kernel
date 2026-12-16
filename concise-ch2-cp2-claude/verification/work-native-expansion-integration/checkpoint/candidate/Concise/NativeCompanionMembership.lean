import Concise.NativeUniquePairMembership
import Concise.NativeCompanionMeaning

/-! The complete defining companion proposition as a reproducible member.
Existence and uniqueness are carried in the problem itself. The original
source admission and construction remain explicit contextual dependencies. -/
noncomputable section
namespace Concise.NativeCompanionMembership
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeGeometryPacket NativeUniquePairCodecs NativeUniquePairMembership
open NativeUniquePairInterpretation NativeCompanionMeaning

def problem := NativeCompanionCore.problem
def code : Nat := encodeCertificate NativeCompanionCore.certificate

theorem code_accepted : checkCode code (encodeProblem problem) = true :=
  (checkCode_encoded NativeCompanionCore.certificate NativeCompanionCore.problem).trans
    NativeCompanionCore.accepted

/-- The arbitrary-code implication uses generic soundness, not the distinguished
certificate or a historical companion theorem. -/
theorem full_statement_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q problem) : FullStatement :=
  problem_iff_full.1 (member_sound h)

theorem native_statement_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q problem) :
    NativeProblem problem (valuationView (packet s ρ q (encodeProblem problem))) :=
  member_native h

theorem solution_member_of_source {compact : Bool}
    (hs : ∃ s : (datum compact).State, (datum compact).Admissible s) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ code problem :=
  member_exists_of_source hs ρ code problem code_accepted

theorem solution_member (compact : Bool) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ code problem :=
  member_exists compact ρ code problem code_accepted

theorem companion_at_source {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q problem) :
    ∃! μ : Fin 2 → ℂ, CompanionRelation s.phase s.direction μ := by
  obtain ⟨t, ht⟩ := h.2.1
  have hn : (∑ i, Complex.normSq (s.direction i)) = 1 := ht.1.2.2
  exact full_statement_of_member h s.phase s.direction hn

theorem companion_at_packet {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q problem) :
    ∃! μ : Fin 2 → ℂ, CompanionRelation
      (packet s ρ q (encodeProblem problem)).phase
      (packet s ρ q (encodeProblem problem)).direction μ := companion_at_source h

theorem companion_in_history {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q problem) (n : Nat) :
    NativeProblem problem (valuationView ((executionDatum compact).orbit n
      (packet s ρ q (encodeProblem problem)))) ∧
      ∃! μ : Fin 2 → ℂ, CompanionRelation
        ((executionDatum compact).orbit n (packet s ρ q (encodeProblem problem))).phase
        ((executionDatum compact).orbit n (packet s ρ q (encodeProblem problem))).direction μ := by
  rw [orbit_packet]
  exact ⟨native_statement_of_member (member_at h n), companion_at_packet (member_at h n)⟩

theorem solution_member_history (compact : Bool) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ code problem ∧ ∀ n : Nat,
      ReproductiveProblemHolds ((executionDatum compact).orbit n
        (packet s ρ code (encodeProblem problem))) ∧
      NativeProblem problem (valuationView ((executionDatum compact).orbit n
        (packet s ρ code (encodeProblem problem)))) ∧
      FullStatement ∧
      (∃! μ : Fin 2 → ℂ, CompanionRelation
        ((executionDatum compact).orbit n (packet s ρ code (encodeProblem problem))).phase
        ((executionDatum compact).orbit n (packet s ρ code (encodeProblem problem))).direction μ) := by
  obtain ⟨s, hs⟩ := solution_member compact ρ
  refine ⟨s, hs, fun n => ?_⟩
  exact ⟨(member_history hs n).2.2.1, (companion_in_history hs n).1,
    full_statement_of_member hs, (companion_in_history hs n).2⟩

end Concise.NativeCompanionMembership
