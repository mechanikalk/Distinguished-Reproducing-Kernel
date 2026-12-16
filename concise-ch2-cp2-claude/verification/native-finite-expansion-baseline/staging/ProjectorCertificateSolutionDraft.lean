import Concise.ProjectorCertificateSemanticsDraft
import Concise.StoredFactorTransport

/-!
One finite factor-count sentence is genuinely stored as an accepted member in
the existing signed solution. Its own admitted packet's incidence-arithmetic
interpretation supplies the entrywise factor relation used for actual matrices.
Stored vector coordinates are actual valuation-section origin readouts; their
Nat identification is a theorem. History retains the original packet orbit and
all registers. No whole matrix/Hermitian proposition is claimed to be encoded
internally, and these history identities do not assert new operator event
covariance or eliminate complex/module/calibration foundations.
-/

noncomputable section
namespace Concise.ProjectorCertificateSolutionDraft
open SolutionMembership HermitianCycles
open ProjectorCertificateSemanticsDraft
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open scoped Matrix

variable {compact : Bool} {source : (datum compact).State}
variable {ρ : Nat → Nat} {certificate : Nat}

/-- The exact finite factor products live in the same packet that stores them. -/
theorem packet_products (h : ProofMember source ρ certificate formula)
    (values : Nat → CarriedCertificate.PacketPoint h) :
    ProductCertificateCore.evaluate (CarriedCertificate.packetInterpretation h) values
      ProjectorCertificateCoreDraft.inputFactors =
    ProductCertificateCore.evaluate (CarriedCertificate.packetInterpretation h) values
      ProjectorCertificateCoreDraft.outputFactors :=
  CarriedCertificate.product_of_member _ _ h values

theorem factor_of_member (h : ProofMember source ρ certificate formula) (a b c d : ℂ) :
    (a * b) * (c * d) = (b * c) * (a * d) := by
  have hp := packet_products h (fun n => CarriedInterpretation.ofComplex
    (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h) (fourValues a b c d n))
  have he := congrArg (CarriedInterpretation.readout
    (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)) hp
  simp only [CarriedCertificate.packetInterpretation] at he
  rw [CarriedInterpretation.readout_evaluate, CarriedInterpretation.readout_evaluate] at he
  simpa only [CarriedInterpretation.readout_ofComplex, ProductCertificateCore.evaluate,
    ProjectorCertificateCoreDraft.inputFactors, ProjectorCertificateCoreDraft.outputFactors,
    fourValues, KernelFromCore.complexInterpretation, mul_one, mul_assoc] using he

/-- The actual matrix theorem uses the factor relation read out of this packet. -/
theorem outer_product_of_member (h : ProofMember source ρ certificate formula)
    (z r u v : Homogeneous) :
    Matrix.vecMulVec z r * Matrix.vecMulVec u v = (r ⬝ᵥ u) • Matrix.vecMulVec z v :=
  outer_product_from_factors (factor_of_member h) z r u v

theorem rankOne_of_member (h : ProofMember source ρ certificate formula)
    (z w u v : Homogeneous) :
    TraceProjectors.rankOne compact z w * TraceProjectors.rankOne compact u v =
      signedHermitian compact u w • TraceProjectors.rankOne compact z v :=
  rankOne_from_factors (factor_of_member h) compact z w u v

theorem projector_idempotent_of_member (h : ProofMember source ρ certificate formula)
    (z : Homogeneous) (hz : signedHermitian compact z z ≠ 0) :
    TraceProjectors.projector compact z * TraceProjectors.projector compact z =
      TraceProjectors.projector compact z :=
  projector_idempotent_from_factors (factor_of_member h) compact z hz

/-- Three consecutive actual stored scalar-origin readouts, not Nat casts by definition. -/
def storedVector (h : ProofMember source ρ certificate formula) (offset : Nat) : Homogeneous :=
  fun i => CarriedInterpretation.readout (CarriedCertificate.packetState h)
    (CarriedCertificate.packet_admitted h) (StoredFactorTransport.packetValues h (offset + i.val))

theorem storedVector_origin (h : ProofMember source ρ certificate formula) (offset : Nat) (i : Fin 3) :
    storedVector h offset i =
      readOrigin ((CarriedCertificate.packetState h).content (.inr (offset + i.val + 2))) :=
  StoredFactorTransport.registerValues_readout
    (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h) (offset + i.val)

theorem storedVector_nat (h : ProofMember source ρ certificate formula) (offset : Nat) (i : Fin 3) :
    storedVector h offset i = (ρ (offset + i.val) : ℂ) :=
  StoredFactorTransport.packetValues_readout h (offset + i.val)

theorem stored_section (h : ProofMember source ρ certificate formula) (j : Nat) :
    (CarriedCertificate.packetState h).content (.inr (j + 2)) = naturalSection compact (ρ j) :=
  traceCertificatePacket_valuation source ρ certificate formula j

theorem stored_rankOne (h : ProofMember source ρ certificate formula) (a b c d : Nat) :
    TraceProjectors.rankOne compact (storedVector h a) (storedVector h b) *
        TraceProjectors.rankOne compact (storedVector h c) (storedVector h d) =
      signedHermitian compact (storedVector h c) (storedVector h b) •
        TraceProjectors.rankOne compact (storedVector h a) (storedVector h d) :=
  rankOne_of_member h _ _ _ _

/-- Proven conclusions bundled for one point of the original history. -/
def HistoryAlgebra (h : ProofMember source ρ certificate formula) (n : Nat) : Prop :=
  let hn := CarriedCertificate.member_at h n
  CarriedCertificate.packetState hn =
      (executionDatum compact).orbit n (CarriedCertificate.packetState h) ∧
    (∀ j, (CarriedCertificate.packetState hn).content (.inr (j + 2)) =
      naturalSection compact (ρ j)) ∧
    (∀ offset i, storedVector hn offset i = (ρ (offset + i.val) : ℂ)) ∧
    (∀ a b c d,
      TraceProjectors.rankOne compact (storedVector hn a) (storedVector hn b) *
          TraceProjectors.rankOne compact (storedVector hn c) (storedVector hn d) =
        signedHermitian compact (storedVector hn c) (storedVector hn b) •
          TraceProjectors.rankOne compact (storedVector hn a) (storedVector hn d)) ∧
    (∀ offset, signedHermitian compact (storedVector hn offset) (storedVector hn offset) ≠ 0 →
      TraceProjectors.projector compact (storedVector hn offset) *
          TraceProjectors.projector compact (storedVector hn offset) =
        TraceProjectors.projector compact (storedVector hn offset))

theorem algebra_in_history (h : ProofMember source ρ certificate formula) (n : Nat) :
    HistoryAlgebra h n :=
  ⟨CarriedCertificate.packet_at_eq_orbit h n,
    stored_section (CarriedCertificate.member_at h n),
    storedVector_nat (CarriedCertificate.member_at h n),
    stored_rankOne (CarriedCertificate.member_at h n),
    fun offset hz => projector_idempotent_of_member (CarriedCertificate.member_at h n)
      (storedVector (CarriedCertificate.member_at h n) offset) hz⟩

/-- Computed acceptance and the existing realization, with no truth input. -/
theorem solution_member (compact : Bool) (ρ : Nat → Nat) :
    ∃ source : (datum compact).State, ProofMember source ρ code formula := by
  obtain ⟨source, hs⟩ := (datum compact).nonempty
  exact ⟨source, (proofMember_iff source ρ code formula).2 ⟨hs, code_accepted⟩⟩

theorem solution_member_history (compact : Bool) (ρ : Nat → Nat) :
    ∃ (source : (datum compact).State) (h : ProofMember source ρ code formula),
      Geometry.History (traceCertificatePacket source ρ code formula)
        ((fun n => (executionDatum compact).orbit n (traceCertificatePacket source ρ code formula)),
          fun _ => (Geometry.solution (Nat ⊕ Nat)).val.1 compact) ∧
      ∀ n, HistoryAlgebra h n := by
  obtain ⟨source, h⟩ := solution_member compact ρ
  exact ⟨source, h, MemberGeometry.packet_history h, algebra_in_history h⟩

end Concise.ProjectorCertificateSolutionDraft
