import Concise.CarriedInterpretation
import Concise.ProductSolution
import Concise.GeometricNormalization

/-!
Finite certificates interpreted in their own actual geometric packet.

Proof membership supplies both the accepted code and admission of the packet
that physically stores it. Its carried frame therefore supplies the incidence
arithmetic interpretation, without an additional admitted-state argument or
unproved interpretation laws. The same construction works along the packet's
complete actual orbit. Existence of the concrete joint factor member is taken
from the already constructed signed solution, not an existence axiom.

Only the finite factor-count formulas are internally certified here. These
Lean theorems identify their geometric semantics; they do not turn arbitrary
geometric propositions into TraceProof certificates or eliminate the inherited
scalar, module, logical or calibration foundations.
-/

noncomputable section
namespace Concise.CarriedCertificate

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open SolutionMembership

variable {compact : Bool} {s : (datum compact).State} {ρ : Nat → Nat}
variable {code : Nat} {φ : NFormula}

/-- The whole actual state storing this formula and its checked certificate. -/
def packetState (h : ProofMember s ρ code φ) := (MemberGeometry.packetInput h).val

theorem packet_admitted (h : ProofMember s ρ code φ) :
    Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact (Nat ⊕ Nat) (packetState h) :=
  (MemberGeometry.packetInput h).property

abbrev PacketPoint (h : ProofMember s ρ code φ) :=
  CarriedInterpretation.Point (packetState h) (packet_admitted h)

/-- All operation data are the actual packet frame's incidence recipes. -/
def packetInterpretation (h : ProofMember s ρ code φ) :
    PolynomialSemanticsCore.Interpretation (PacketPoint h) :=
  CarriedInterpretation.interpretation (packetState h) (packet_admitted h)

/-- Any accepted factor formula is interpreted in the packet carrying it. -/
theorem product_of_member (p q : ProductCertificateCore.Word)
    (h : ProofMember s ρ code (ProductSolution.formula p q))
    (values : Nat → PacketPoint h) :
    ProductCertificateCore.evaluate (packetInterpretation h) values p =
      ProductCertificateCore.evaluate (packetInterpretation h) values q :=
  ProductSolution.product_of_accepted (packetInterpretation h) values p q code (SolutionMembership.proofMember_checked h)

/-- The same stored conjunction supplies both actual carried product claims. -/
theorem joint_products_of_member (h : ProofMember s ρ code ProductSolution.jointFormula)
    (values : Nat → PacketPoint h) :
    ProductCertificateCore.evaluate (packetInterpretation h) values ProductCertificateCore.numerator =
        ProductCertificateCore.evaluate (packetInterpretation h) values ProductCertificateCore.collected ∧
      ProductCertificateCore.evaluate (packetInterpretation h) values ProductCertificateCore.denominator =
        ProductCertificateCore.evaluate (packetInterpretation h) values ProductCertificateCore.collected := by
  have ht := ProductSolution.joint_formulas_of_accepted code (SolutionMembership.proofMember_checked h)
  exact ⟨ProductCertificateCore.product_of_formula (packetInterpretation h) values _ _ ht.1,
    ProductCertificateCore.product_of_formula (packetInterpretation h) values _ _ ht.2⟩

/-- Reproduction preserves admission as well as the very same accepted code. -/
theorem member_at (h : ProofMember s ρ code φ) (n : Nat) :
    ProofMember ((datum compact).orbit n s) ρ code φ :=
  (proofMember_iff _ _ _ _).mpr
    ⟨(datum compact).orbit_admissible ((proofMember_iff _ _ _ _).mp h).1 n, SolutionMembership.proofMember_checked h⟩

/-- This is the original execution orbit, not a different family of packets. -/
theorem packet_at_eq_orbit (h : ProofMember s ρ code φ) (n : Nat) :
    packetState (member_at h n) = (executionDatum compact).orbit n (packetState h) := by
  simp only [packetState, MemberGeometry.packetInput, traceCertificatePacket, orbit_formulaPacket]

/-- Each frame in the actual history interprets the unchanged joint formula. -/
theorem joint_products_in_history (h : ProofMember s ρ code ProductSolution.jointFormula)
    (n : Nat) (values : Nat → PacketPoint (member_at h n)) :
    ProductCertificateCore.evaluate (packetInterpretation (member_at h n)) values
        ProductCertificateCore.numerator =
        ProductCertificateCore.evaluate (packetInterpretation (member_at h n)) values
          ProductCertificateCore.collected ∧
      ProductCertificateCore.evaluate (packetInterpretation (member_at h n)) values
        ProductCertificateCore.denominator =
        ProductCertificateCore.evaluate (packetInterpretation (member_at h n)) values
          ProductCertificateCore.collected :=
  joint_products_of_member (member_at h n) values

/-- The same admitted packet supplies the geometric number readouts. This is
a Lean semantic bridge, not an internal certificate of the geometric identity. -/
theorem packet_normalization (h : ProofMember s ρ code φ)
    (x p : HermitianCycles.Homogeneous) (hd : QuadranceSpread.PairDomain compact x p) :
    CarriedInterpretation.add (packetState h) (packet_admitted h)
      (GeometricNormalization.quadrance (packetState h) (packet_admitted h) x p hd)
      (GeometricNormalization.pointLineSpread (packetState h) (packet_admitted h) x p hd) =
      CarriedInterpretation.one (packetState h) (packet_admitted h) :=
  GeometricNormalization.quadrance_add_spread (packetState h) (packet_admitted h) x p hd

theorem normalization_in_history (h : ProofMember s ρ code φ) (n : Nat)
    (x p : HermitianCycles.Homogeneous) (hd : QuadranceSpread.PairDomain compact x p) :
    packetState (member_at h n) = (executionDatum compact).orbit n (packetState h) ∧
      CarriedInterpretation.add (packetState (member_at h n)) (packet_admitted (member_at h n))
        (GeometricNormalization.quadrance (packetState (member_at h n))
          (packet_admitted (member_at h n)) x p hd)
        (GeometricNormalization.pointLineSpread (packetState (member_at h n))
          (packet_admitted (member_at h n)) x p hd) =
        CarriedInterpretation.one (packetState (member_at h n))
          (packet_admitted (member_at h n)) :=
  ⟨packet_at_eq_orbit h n, packet_normalization (member_at h n) x p hd⟩

/-- The packet's geometric number line has distinct constructed zero and unit. -/
theorem packet_zero_ne_one (h : ProofMember s ρ code φ) :
    CarriedInterpretation.zero (packetState h) (packet_admitted h) ≠
      CarriedInterpretation.one (packetState h) (packet_admitted h) := by
  intro heq
  have hc := congrArg (CarriedInterpretation.readout (packetState h) (packet_admitted h)) heq
  rw [CarriedInterpretation.readout_zero, CarriedInterpretation.readout_one] at hc
  exact zero_ne_one hc

/-- Both signs have the concrete checked factor member, with this nontrivial
carried interpretation at every event. No admitted state is an input premise. -/
theorem constructed_member_history (compact : Bool) (ρ : Nat → Nat) :
    ∃ (s : (datum compact).State)
      (h : ProofMember s ρ ProductSolution.jointCode ProductSolution.jointFormula),
      ∀ n, CarriedInterpretation.zero (packetState (member_at h n))
          (packet_admitted (member_at h n)) ≠
        CarriedInterpretation.one (packetState (member_at h n))
          (packet_admitted (member_at h n)) := by
  obtain ⟨s, h⟩ := ProductSolution.solution_member compact ρ
  exact ⟨s, h, fun n => packet_zero_ne_one (member_at h n)⟩

/-- Existence together with the interpreted claims at every actual event. -/
theorem constructed_product_history (compact : Bool) (ρ : Nat → Nat) :
    ∃ (s : (datum compact).State)
      (h : ProofMember s ρ ProductSolution.jointCode ProductSolution.jointFormula),
      ∀ n, packetState (member_at h n) = (executionDatum compact).orbit n (packetState h) ∧
        ∀ values : Nat → PacketPoint (member_at h n),
          ProductCertificateCore.evaluate (packetInterpretation (member_at h n)) values
            ProductCertificateCore.numerator =
            ProductCertificateCore.evaluate (packetInterpretation (member_at h n)) values
              ProductCertificateCore.collected ∧
          ProductCertificateCore.evaluate (packetInterpretation (member_at h n)) values
            ProductCertificateCore.denominator =
            ProductCertificateCore.evaluate (packetInterpretation (member_at h n)) values
              ProductCertificateCore.collected := by
  obtain ⟨s, h⟩ := ProductSolution.solution_member compact ρ
  exact ⟨s, h, fun n => ⟨packet_at_eq_orbit h n,
    fun values => joint_products_in_history h n values⟩⟩

end Concise.CarriedCertificate
