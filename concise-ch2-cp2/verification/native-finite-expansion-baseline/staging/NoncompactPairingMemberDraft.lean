import Concise.NoncompactPairing
import Concise.CubicSolution

/-!
An arbitrary accepted cubic coefficient certificate determines the noncompact
Hermitian pairing from inverse table values on the physical open ball. The
coefficient formula is internal; existence and uniqueness of the geometric form
are external semantic consequences in the existing complex homogeneous carrier.
The proof code, source state and valuation remain arbitrary. No whole-history
interface or new internally encoded geometric proposition is asserted here.
-/
noncomputable section
namespace Concise.NoncompactPairingMember

open ArbitraryHermitianGeometry HermitianCycles GenericTraceProjectors
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.KernelJetCarrier
open SolutionMembership

/-- The literal coefficient table is observed only on the physical ball. -/
def TableCompatible (B : HermitianForm Homogeneous) : Prop :=
  (∀ x y, B y x = star (B x y)) ∧
    ∀ u : HyperbolicTopology.Ball,
      ((B (affineLift u.val) (affineLift u.val)) ^ 3)⁻¹ =
        (KernelFromCore.tableValue (-(u.val 0 * star (u.val 0)))
          (-(u.val 1 * star (u.val 1))))⁻¹

theorem pairing_unique_of_accepted (B : HermitianForm Homogeneous)
    (hB : TableCompatible B) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true) :
    B = signedForm false := by
  apply NoncompactPairing.noncompact_kernel_pairing_unique B hB.1
  intro u
  exact (hB.2 u).trans
    (CubicSolution.noncompact_kernel_of_accepted u.val u.val q hq).symm

/-- Any accepted proof of the stored coefficient formula supplies existence
and uniqueness without assuming kernel data outside the ball. -/
theorem pairing_exists_unique_of_accepted (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true) :
    ∃! B : HermitianForm Homogeneous, TableCompatible B := by
  refine ⟨signedForm false, ⟨signedForm_hermitian false, ?_⟩, ?_⟩
  · intro u
    rw [signedForm_apply, affine_pairing]
    simpa [kernel, signedDenominator, sub_eq_add_neg] using
      CubicSolution.noncompact_kernel_of_accepted u.val u.val q hq
  · intro B hB
    exact pairing_unique_of_accepted B hB q hq

/-- A member of either signed solution supplies the same coefficient proof;
the resulting noncompact pairing theorem is its semantic consequence. -/
theorem pairing_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → Nat} {q : Nat}
    (hm : ProofMember s ρ q CubicCertificate.formula) :
    ∃! B : HermitianForm Homogeneous, TableCompatible B :=
  pairing_exists_unique_of_accepted q (proofMember_checked hm)

end Concise.NoncompactPairingMember
