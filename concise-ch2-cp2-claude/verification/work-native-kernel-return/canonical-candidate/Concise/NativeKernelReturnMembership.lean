import Concise.NativeEqualityProblemMembership
import Concise.NativeKernelReturnProblemMeaning

/-! Whole kernel invariance under every unitary transformation as an actual
encoded reproductive member. Source admission and history retain their
existing construction dependencies. -/
noncomputable section
namespace Concise.NativeKernelReturnMembership
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeGeometryPacket NativeEqualityCodecs NativeEqualityProblemMembership
open NativeEqualityProblemInterpretation NativeKernelReturnProblemMeaning

def problem := NativeKernelReturnProblemCore.problem
def code (compact : Bool) : Nat := encodeProof (NativeKernelReturnCore.certificate compact)

theorem code_accepted (compact : Bool) : checkCode (code compact) (encodeProblem (problem compact)) = true :=
  (checkCode_encoded (NativeKernelReturnCore.certificate compact) (problem compact)).trans
    (NativeKernelReturnProblemCore.accepted compact)

theorem full_statement_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q (problem compact)) : FullStatement compact :=
  (problem_iff_full compact).1 (member_sound h)

theorem native_statement_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q (problem compact)) :
    NativeProblem (problem compact) (valuationView (packet s ρ q (encodeProblem (problem compact)))) :=
  member_native h

theorem whole_kernel_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q (problem compact))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1) :
    (fun z w => Drk.FPL.KernelJetCarrier.kernel compact 3 (U.mulVec z) (U.mulVec w)) =
      Drk.FPL.KernelJetCarrier.kernel compact 3 := full_statement_of_member h U hU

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

end Concise.NativeKernelReturnMembership
