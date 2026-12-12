import Concise.PhaseRecovery
import Concise.CubicSolution

/-!
The accepted internal cubic coefficient formula determines both signed kernel
responses on the physical ball. An arbitrary compatible sesquilinear form is
classified up to a cube-root scalar; its anchor-normalized form is Hermitian and
its projector and ratio readouts are determined. No Hermitian predicate on the
candidate form is assumed. Complex scalars, the carrier, chart, ball and exponent
remain given. These are external semantic consequences of coefficient membership,
not newly encoded geometric propositions or whole-history independence claims.
-/
noncomputable section
namespace Concise.PhasePairingMember

open ArbitraryHermitianGeometry HermitianCycles GenericTraceProjectors NoncompactPairing
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.KernelJetCarrier
open SolutionMembership

/-- Only the signed diagonal table response on the common physical ball. -/
def TableCompatible (compact : Bool) (B : HermitianForm Homogeneous) : Prop :=
  ∀ u : HyperbolicTopology.Ball,
    (if compact then (B (affineLift u.val) (affineLift u.val)) ^ 3
      else ((B (affineLift u.val) (affineLift u.val)) ^ 3)⁻¹) =
      if compact then
        KernelFromCore.tableValue (u.val 0 * star (u.val 0)) (u.val 1 * star (u.val 1))
      else
        (KernelFromCore.tableValue (-(u.val 0 * star (u.val 0)))
          (-(u.val 1 * star (u.val 1))))⁻¹

theorem compatible_iff_kernel_of_accepted (compact : Bool) (B : HermitianForm Homogeneous)
    (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true) :
    TableCompatible compact B ↔ PhaseRecovery.BallKernelCompatible compact B := by
  have response (u : HyperbolicTopology.Ball) :
      kernel compact 3 u.val u.val =
        if compact then
          KernelFromCore.tableValue (u.val 0 * star (u.val 0)) (u.val 1 * star (u.val 1))
        else
          (KernelFromCore.tableValue (-(u.val 0 * star (u.val 0)))
            (-(u.val 1 * star (u.val 1))))⁻¹ := by
    cases compact
    · exact CubicSolution.noncompact_kernel_of_accepted u.val u.val q hq
    · exact CubicSolution.compact_kernel_of_accepted u.val u.val q hq
  unfold TableCompatible PhaseRecovery.BallKernelCompatible
  simp only [response]

theorem pairing_classification_of_accepted (compact : Bool) (B : HermitianForm Homogeneous)
    (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true) :
    TableCompatible compact B ↔ ∃ c : ℂ, c ^ 3 = 1 ∧ B = c • signedForm compact :=
  (compatible_iff_kernel_of_accepted compact B q hq).trans
    (PhaseRecovery.kernel_pairing_classification compact B)

theorem pairing_normalized_of_accepted (compact : Bool) (B : HermitianForm Homogeneous)
    (hB : TableCompatible compact B) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true) :
    (B anchor anchor)⁻¹ • B = signedForm compact :=
  PhaseRecovery.kernel_pairing_normalized compact B
    ((compatible_iff_kernel_of_accepted compact B q hq).mp hB)

theorem normalized_hermitian_of_accepted (compact : Bool) (B : HermitianForm Homogeneous)
    (hB : TableCompatible compact B) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true)
    (x y : Homogeneous) :
    ((B anchor anchor)⁻¹ • B) y x = star (((B anchor anchor)⁻¹ • B) x y) :=
  PhaseRecovery.kernel_normalized_hermitian compact B
    ((compatible_iff_kernel_of_accepted compact B q hq).mp hB) x y

theorem projector_of_accepted (compact : Bool) (B : HermitianForm Homogeneous)
    (hB : TableCompatible compact B) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true)
    (p : Homogeneous) : projector B p = projector (signedForm compact) p :=
  PhaseRecovery.kernel_projector compact B
    ((compatible_iff_kernel_of_accepted compact B q hq).mp hB) p

/-- Ordinary projection uniqueness retains the nonnull pole. -/
theorem projection_exists_unique_of_accepted (compact : Bool) (B : HermitianForm Homogeneous)
    (hB : TableCompatible compact B) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true)
    (x p : Homogeneous) (hp : B p p ≠ 0) :
    ∃! y : Homogeneous, B y p = 0 ∧ ∃ a : ℂ, x - y = a • p :=
  PhaseRecovery.kernel_projection_exists_unique compact B
    ((compatible_iff_kernel_of_accepted compact B q hq).mp hB) x p hp

/-- Equality of the totalized readouts; geometric normalization keeps its domains. -/
theorem quadrance_spread_of_accepted (compact : Bool) (B : HermitianForm Homogeneous)
    (hB : TableCompatible compact B) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true)
    (x p : Homogeneous) :
    B (x - projector B p x) (x - projector B p x) / B x x =
        QuadranceSpread.quadrance compact x p ∧
      B (projector B p x) (projector B p x) / B x x =
        QuadranceSpread.pointLineSpread compact x p :=
  PhaseRecovery.kernel_quadrance_spread compact B
    ((compatible_iff_kernel_of_accepted compact B q hq).mp hB) x p

/-- Fixing the measured anchor to one removes exactly the scalar phase. -/
theorem normalized_exists_unique_of_accepted (compact : Bool) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true) :
    ∃! B : HermitianForm Homogeneous,
      TableCompatible compact B ∧ B anchor anchor = 1 := by
  refine ⟨signedForm compact, ⟨?_, PhaseRecovery.signed_anchor compact⟩, ?_⟩
  · apply (compatible_iff_kernel_of_accepted compact _ q hq).mpr
    simpa only [one_smul] using
      PhaseRecovery.kernel_compatible_of_phase compact 1 (by simp)
  · intro B hB
    have h := pairing_normalized_of_accepted compact B hB.1 q hq
    simpa only [hB.2, inv_one, one_smul] using h

/-- Every member interface keeps the same face, state, valuation and code. -/
theorem compatible_iff_kernel_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → Nat} {q : Nat}
    (hm : ProofMember s ρ q CubicCertificate.formula) (B : HermitianForm Homogeneous) :
    TableCompatible compact B ↔ PhaseRecovery.BallKernelCompatible compact B :=
  compatible_iff_kernel_of_accepted compact B q (proofMember_checked hm)

theorem pairing_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → Nat} {q : Nat}
    (hm : ProofMember s ρ q CubicCertificate.formula) (B : HermitianForm Homogeneous) :
    TableCompatible compact B ↔ ∃ c : ℂ, c ^ 3 = 1 ∧ B = c • signedForm compact :=
  pairing_classification_of_accepted compact B q (proofMember_checked hm)

theorem normalized_exists_unique_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → Nat} {q : Nat} (hm : ProofMember s ρ q CubicCertificate.formula) :
    ∃! B : HermitianForm Homogeneous,
      TableCompatible compact B ∧ B anchor anchor = 1 :=
  normalized_exists_unique_of_accepted compact q (proofMember_checked hm)

theorem normalized_pairing_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → Nat} {q : Nat} (hm : ProofMember s ρ q CubicCertificate.formula)
    (B : HermitianForm Homogeneous) (hB : TableCompatible compact B) :
    (B anchor anchor)⁻¹ • B = signedForm compact :=
  pairing_normalized_of_accepted compact B hB q (proofMember_checked hm)

theorem normalized_hermitian_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → Nat} {q : Nat} (hm : ProofMember s ρ q CubicCertificate.formula)
    (B : HermitianForm Homogeneous) (hB : TableCompatible compact B) (x y : Homogeneous) :
    ((B anchor anchor)⁻¹ • B) y x = star (((B anchor anchor)⁻¹ • B) x y) :=
  normalized_hermitian_of_accepted compact B hB q (proofMember_checked hm) x y

theorem projector_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → Nat} {q : Nat} (hm : ProofMember s ρ q CubicCertificate.formula)
    (B : HermitianForm Homogeneous) (hB : TableCompatible compact B) (p : Homogeneous) :
    projector B p = projector (signedForm compact) p :=
  projector_of_accepted compact B hB q (proofMember_checked hm) p

theorem projection_exists_unique_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → Nat} {q : Nat} (hm : ProofMember s ρ q CubicCertificate.formula)
    (B : HermitianForm Homogeneous) (hB : TableCompatible compact B)
    (x p : Homogeneous) (hp : B p p ≠ 0) :
    ∃! y : Homogeneous, B y p = 0 ∧ ∃ a : ℂ, x - y = a • p :=
  projection_exists_unique_of_accepted compact B hB q (proofMember_checked hm) x p hp

theorem quadrance_spread_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → Nat} {q : Nat} (hm : ProofMember s ρ q CubicCertificate.formula)
    (B : HermitianForm Homogeneous) (hB : TableCompatible compact B) (x p : Homogeneous) :
    B (x - projector B p x) (x - projector B p x) / B x x =
        QuadranceSpread.quadrance compact x p ∧
      B (projector B p x) (projector B p x) / B x x =
        QuadranceSpread.pointLineSpread compact x p :=
  quadrance_spread_of_accepted compact B hB q (proofMember_checked hm) x p

end Concise.PhasePairingMember
