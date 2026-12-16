import Concise.NativeFiniteSumMembership
import Concise.NativeExpansionMeaning

/-! The complete arbitrary finite-expansion transport law as an actual
encoded reproductive member. Source admission and history retain their
existing construction dependencies. -/
noncomputable section
namespace Concise.NativeExpansionMembership
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeGeometryPacket NativeFiniteSumCodecs NativeFiniteSumMembership
open NativeFiniteSumInterpretation NativeExpansionMeaning

def problem := NativeExpansionCore.problem
def code (compact : Bool) : Nat := encodeProof (NativeExpansionCore.certificate compact)

theorem code_accepted (compact : Bool) : checkCode (code compact) (encodeProblem (problem compact)) = true :=
  (checkCode_encoded (NativeExpansionCore.certificate compact) (problem compact)).trans
    (NativeExpansionCore.accepted compact)

theorem full_statement_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q (problem compact)) : FullStatement compact :=
  (problem_iff_full compact).1 (member_sound h)

theorem native_statement_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q (problem compact)) :
    NativeProblem (problem compact) (valuationView (packet s ρ q (encodeProblem (problem compact)))) :=
  member_native h

theorem expansion_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q (problem compact))
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : Drk.FPL.GlobalReturnSuccessor.sectionSpan compact)
    (p : Drk.FPL.GeneratedSectionPresentations.Expansion compact f) :
    Finsupp.linearCombination ℂ
      (fun w => Drk.FPL.KernelJetCarrier.kernelSection compact 3 (U.mulVec w)) p.val =
        Drk.FPL.KernelSectionTransport.pullback U
          (f : Drk.FPL.GlobalReturnSuccessor.Section) :=
  full_statement_of_member h U f p

theorem solution_member_of_source {compact : Bool}
    (hs : ∃ s : (datum compact).State, (datum compact).Admissible s) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ (code compact) (problem compact) :=
  member_exists_of_source hs ρ (code compact) (problem compact) (code_accepted compact)

theorem solution_member (compact : Bool) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ (code compact) (problem compact) :=
  member_exists compact ρ (code compact) (problem compact) (code_accepted compact)

theorem solution_member_history (compact : Bool) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ (code compact) (problem compact) ∧ ∀ n : Nat,
      ReproductiveProblemHolds ((executionDatum compact).orbit n
        (packet s ρ (code compact) (encodeProblem (problem compact)))) ∧
      NativeProblem (problem compact) (valuationView ((executionDatum compact).orbit n
        (packet s ρ (code compact) (encodeProblem (problem compact))))) ∧ FullStatement compact := by
  obtain ⟨s, hs⟩ := solution_member compact ρ
  refine ⟨s, hs, fun n => ?_⟩
  refine ⟨(member_history hs n).2.2.1, ?_, full_statement_of_member hs⟩
  rw [orbit_packet]
  exact native_statement_of_member (member_at hs n)

end Concise.NativeExpansionMembership
