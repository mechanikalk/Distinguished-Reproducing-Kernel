import Concise.NativeEqualityProblemMembership
import Concise.NativeFrameKernelMeaning

/-! Whole kernel return of the actual carried frame as a checked reproductive
member. The native proof needs only its two unit-frame premises; the source
endpoint reads these premises and kernel carriage directly from reproduction. -/
noncomputable section
namespace Concise.NativeFrameKernelMembership
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.GlobalReturnSuccessor
open NativeGeometryPacket NativeEqualityCodecs NativeEqualityProblemMembership
open NativeEqualityProblemInterpretation NativeFrameKernelMeaning

def problem := NativeFrameKernelCore.problem
def code (compact : Bool) : Nat := encodeProof (NativeFrameKernelCore.certificate compact)

theorem code_accepted (compact : Bool) : checkCode (code compact) (encodeProblem (problem compact)) = true :=
  (checkCode_encoded (NativeFrameKernelCore.certificate compact) (problem compact)).trans
    (NativeFrameKernelCore.accepted compact)

theorem full_statement_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q (problem compact)) : FullStatement compact :=
  (problem_iff_full compact).1 (member_sound h)

theorem native_statement_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q (problem compact)) :
    NativeProblem (problem compact) (valuationView (packet s ρ q (encodeProblem (problem compact)))) :=
  member_native h

theorem kernel_at_source {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q (problem compact)) :
    (fun z w => s.kernelIn ((stateGenerator s).mulVec z) ((stateGenerator s).mulVec w)) = s.kernelIn := by
  obtain ⟨t, ht⟩ := h.2.1
  have hk := full_statement_of_member h s.phase s.direction ht.1.2.1 ht.1.2.2
  have hsource : s.kernelIn = Drk.FPL.KernelJetCarrier.kernel compact 3 := ht.1.1
  rw [hsource]
  exact hk

theorem kernel_at_packet {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q (problem compact)) :
    let p := packet s ρ q (encodeProblem (problem compact))
    (fun z w => p.kernelIn ((stateGenerator p).mulVec z) ((stateGenerator p).mulVec w)) = p.kernelIn :=
  kernel_at_source h

theorem solution_member_of_source {compact : Bool}
    (hs : ∃ s : (datum compact).State, (datum compact).Admissible s) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ (code compact) (problem compact) :=
  member_exists_of_source hs ρ (code compact) (problem compact) (code_accepted compact)

theorem solution_member (compact : Bool) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ (code compact) (problem compact) :=
  member_exists compact ρ (code compact) (problem compact) (code_accepted compact)

theorem kernel_in_history {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q (problem compact)) (n : Nat) :
    let p := (executionDatum compact).orbit n (packet s ρ q (encodeProblem (problem compact)))
    NativeProblem (problem compact) (valuationView p) ∧
      (fun z w => p.kernelIn ((stateGenerator p).mulVec z) ((stateGenerator p).mulVec w)) = p.kernelIn := by
  dsimp only
  rw [orbit_packet]
  exact ⟨native_statement_of_member (member_at h n), kernel_at_packet (member_at h n)⟩

theorem solution_member_history (compact : Bool) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ (code compact) (problem compact) ∧ ∀ n : Nat,
      ReproductiveProblemHolds ((executionDatum compact).orbit n
        (packet s ρ (code compact) (encodeProblem (problem compact)))) ∧
      NativeProblem (problem compact) (valuationView ((executionDatum compact).orbit n
        (packet s ρ (code compact) (encodeProblem (problem compact))))) ∧
      FullStatement compact ∧
      (let p := (executionDatum compact).orbit n
        (packet s ρ (code compact) (encodeProblem (problem compact)))
       (fun z w => p.kernelIn ((stateGenerator p).mulVec z) ((stateGenerator p).mulVec w)) = p.kernelIn) := by
  obtain ⟨s, hs⟩ := solution_member compact ρ
  exact ⟨s, hs, fun n => ⟨(member_history hs n).2.2.1, (kernel_in_history hs n).1,
    full_statement_of_member hs, (kernel_in_history hs n).2⟩⟩

end Concise.NativeFrameKernelMembership
