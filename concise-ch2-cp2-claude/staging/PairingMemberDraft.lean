import Concise.PairingRecovery
import Concise.CubicSolution

/-!
The same internally certified cubic coefficient table determines the compact
Hermitian pairing in the existing complex homogeneous carrier. Acceptance and
membership concern the coefficient formula; geometric form existence and
uniqueness remain external semantic consequences. The accepted code, source,
valuation and packet are arbitrary and unchanged. The accepted-code and bare
membership routes avoid fixed certificates and independent cubic normalization.
The whole-history interface retains separately recorded geometric dependencies.
-/
noncomputable section
namespace Concise.PairingMember

open ArbitraryHermitianGeometry HermitianCycles GenericTraceProjectors
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.KernelJetCarrier
open SolutionMembership

/-- Compatibility with the literal finite coefficient table, not an assumed
equality to a preselected geometric form. -/
def TableCompatible (B : HermitianForm Homogeneous) : Prop :=
  (∀ x y, B y x = star (B x y)) ∧
    ∀ u : Affine,
      (B (affineLift u) (affineLift u)) ^ 3 =
        KernelFromCore.tableValue (u 0 * star (u 0)) (u 1 * star (u 1))

theorem pairing_unique_of_accepted (B : HermitianForm Homogeneous)
    (hB : TableCompatible B) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true) :
    B = signedForm true := by
  apply PairingRecovery.compact_kernel_pairing_unique B hB.1
  intro u
  exact (hB.2 u).trans (CubicSolution.compact_kernel_of_accepted u u q hq).symm

/-- An arbitrary accepted coefficient proof supplies both existence and
uniqueness of the table-compatible compact pairing. -/
theorem pairing_exists_unique_of_accepted (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true) :
    ∃! B : HermitianForm Homogeneous, TableCompatible B := by
  refine ⟨signedForm true, ⟨signedForm_hermitian true, ?_⟩, ?_⟩
  · intro u
    rw [signedForm_apply, affine_pairing]
    simpa [kernel, signedDenominator] using
      CubicSolution.compact_kernel_of_accepted u u q hq
  · intro B hB
    exact pairing_unique_of_accepted B hB q hq

/-- Membership in either signed solution carries this same coefficient
certificate and therefore determines the compact pairing. -/
theorem pairing_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → Nat} {q : Nat}
    (hm : ProofMember s ρ q CubicCertificate.formula) :
    ∃! B : HermitianForm Homogeneous, TableCompatible B :=
  pairing_exists_unique_of_accepted q (proofMember_checked hm)

/-- The unique-pairing consequence accompanies the exact member's history;
it is not encoded as a new geometric proposition inside the packet. -/
theorem pairing_member_history {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → Nat} {q : Nat}
    (hm : ProofMember s ρ q CubicCertificate.formula) :
    Geometry.History (traceCertificatePacket s ρ q CubicCertificate.formula)
      ((fun n => (executionDatum compact).orbit n
          (traceCertificatePacket s ρ q CubicCertificate.formula)),
        fun _ => (Geometry.solution (Nat ⊕ Nat)).val.1 compact) ∧
      ∃! B : HermitianForm Homogeneous, TableCompatible B :=
  ⟨MemberGeometry.packet_history hm, pairing_of_member hm⟩

end Concise.PairingMember
