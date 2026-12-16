import Concise.ProjectionCoefficientSemantics
import Concise.CarriedCertificate
import Concise.CarriedTransport

/-!
The finite projection-numerator reductions have an actual stored proof member.
Any accepted inherited code for this closed formula supplies coefficient truth;
its own packet frame interprets the resulting signed residual and constructed
quadrance/spread identity. The complete original packet orbit is retained.

Vectors x,p remain external semantic arguments, not encoded registers of the
closed coefficient formula. The history theorem holds these arguments fixed;
the separate one-event theorem moves both vectors and the carried number points
by the actual event. Hermitian/module laws, nonnull domains, field normalization
and incidence-division semantics remain explicit inherited foundations.
Only the finite coefficient reductions are internally certified.
-/
noncomputable section
namespace Concise.ProjectionSolution

open HermitianCycles
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open SolutionMembership

def formula : NFormula := CubicCheckerBridge.sentence ProjectionCoefficientCore.formula
def code : Nat := ProductSolution.code ProjectionCoefficientCore.certificate

theorem code_accepted : checkTraceProofCode code (encodeNFormula formula) = true :=
  ProductSolution.code_accepted _ _ ProjectionCoefficientCore.accepted

/-- Generic inherited soundness supplies truth without reconstructing a core
proof tree or using the fixed accepted certificate. -/
theorem formula_of_accepted (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula formula) = true) :
    CubicCheckerCore.Holds ProjectionCoefficientCore.formula :=
  (CubicCheckerBridge.sentence_meaning (fun _ => 0) _).1
    (ConstructiveCertifiedSoundness.legacy_checked_sound q formula hq (fun _ => 0))

theorem projected_norm_of_accepted (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula formula) = true) :
    signedHermitian compact (QuadranceSpread.projected compact x p)
      (QuadranceSpread.projected compact x p) =
      QuadranceSpread.gramDet2 compact x p / signedHermitian compact p p :=
  ProjectionCoefficientSemantics.projected_norm_of_formula compact x p hp (formula_of_accepted q hq)

theorem quadrance_add_spread_of_accepted (compact : Bool) (x p : Homogeneous)
    (hd : QuadranceSpread.PairDomain compact x p) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula formula) = true) :
    QuadranceSpread.quadrance compact x p + QuadranceSpread.pointLineSpread compact x p = 1 :=
  ProjectionCoefficientSemantics.quadrance_add_spread_of_formula compact x p hd (formula_of_accepted q hq)

variable {compact : Bool} {Index : Type*}

theorem carried_quadrance_add_spread_of_accepted
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (x p : Homogeneous) (hd : QuadranceSpread.PairDomain compact x p) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula formula) = true) :
    CarriedInterpretation.add s hs (GeometricNormalization.quadrance s hs x p hd)
      (GeometricNormalization.pointLineSpread s hs x p hd) = CarriedInterpretation.one s hs := by
  apply CarriedInterpretation.readout_injective s hs
  rw [CarriedInterpretation.readout_add, GeometricNormalization.readout_quadrance,
    GeometricNormalization.readout_pointLineSpread, CarriedInterpretation.readout_one]
  exact quadrance_add_spread_of_accepted compact x p hd q hq

/-- Both the retained vector and normalization points are the actual
constructed objects in this admitted frame. Null or zero projections are allowed. -/
def ProjectionClaims (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (x p : Homogeneous) (hd : QuadranceSpread.PairDomain compact x p) : Prop :=
  signedHermitian compact (GeometricNormalization.projected s hs x p hd.2)
      (GeometricNormalization.projected s hs x p hd.2) =
    QuadranceSpread.gramDet2 compact x p / signedHermitian compact p p ∧
  CarriedInterpretation.add s hs (GeometricNormalization.quadrance s hs x p hd)
    (GeometricNormalization.pointLineSpread s hs x p hd) = CarriedInterpretation.one s hs

theorem projection_of_accepted
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (x p : Homogeneous) (hd : QuadranceSpread.PairDomain compact x p) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula formula) = true) :
    ProjectionClaims s hs x p hd := by
  constructor
  · rw [GeometricNormalization.projected_eq]
    exact projected_norm_of_accepted compact x p hd.2 q hq
  · exact carried_quadrance_add_spread_of_accepted s hs x p hd q hq

variable {source : (datum compact).State} {ρ : Nat → Nat} {q : Nat}

theorem projection_of_member (h : ProofMember source ρ q formula)
    (x p : Homogeneous) (hd : QuadranceSpread.PairDomain compact x p) :
    ProjectionClaims (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h) x p hd :=
  projection_of_accepted _ _ x p hd q (SolutionMembership.proofMember_checked h)

/-- The original orbit carries the unchanged coefficient sentence and code;
external vector parameters can be interpreted in each actual admitted frame. -/
theorem projection_in_history (h : ProofMember source ρ q formula) (n : Nat)
    (x p : Homogeneous) (hd : QuadranceSpread.PairDomain compact x p) :
    CarriedCertificate.packetState (CarriedCertificate.member_at h n) =
        (executionDatum compact).orbit n (CarriedCertificate.packetState h) ∧
      ProjectionClaims (CarriedCertificate.packetState (CarriedCertificate.member_at h n))
        (CarriedCertificate.packet_admitted (CarriedCertificate.member_at h n)) x p hd :=
  ⟨CarriedCertificate.packet_at_eq_orbit h n, projection_of_member (CarriedCertificate.member_at h n) x p hd⟩

theorem packet_next_eq (h : ProofMember source ρ q formula) :
    CarriedCertificate.packetState (CarriedCertificate.member_at h 1) =
      LogicTransport.next (CarriedCertificate.packetState h) := by
  change CarriedCertificate.packetState (CarriedCertificate.member_at h 1) =
    (executionDatum compact).orbit 1 (CarriedCertificate.packetState h)
  exact CarriedCertificate.packet_at_eq_orbit h 1

/-- One actual event moves the projection vector, both normalization points,
and their accepted-code identity, with nonnull domains transported by isometry. -/
theorem projection_next_of_member (h : ProofMember source ρ q formula)
    (x p : Homogeneous) (hd : QuadranceSpread.PairDomain compact x p) :
    let s := CarriedCertificate.packetState h
    let hs := CarriedCertificate.packet_admitted h
    let sn := LogicTransport.next s
    let hsn := LogicTransport.next_admitted hs
    let xn := LogicTransport.eventLinear s x
    let pn := LogicTransport.eventLinear s p
    let hdn := CarriedTransport.event_pairDomain s hs x p hd
    CarriedCertificate.packetState (CarriedCertificate.member_at h 1) = sn ∧
      LogicTransport.eventLinear s (GeometricNormalization.projected s hs x p hd.2) =
        GeometricNormalization.projected sn hsn xn pn hdn.2 ∧
      CarriedTransport.move s hs (GeometricNormalization.quadrance s hs x p hd) =
        GeometricNormalization.quadrance sn hsn xn pn hdn ∧
      CarriedTransport.move s hs (GeometricNormalization.pointLineSpread s hs x p hd) =
        GeometricNormalization.pointLineSpread sn hsn xn pn hdn ∧
      CarriedInterpretation.add sn hsn (GeometricNormalization.quadrance sn hsn xn pn hdn)
        (GeometricNormalization.pointLineSpread sn hsn xn pn hdn) = CarriedInterpretation.one sn hsn := by
  dsimp only
  refine ⟨packet_next_eq h, CarriedTransport.event_projected _ _ x p hd.2,
    CarriedTransport.move_quadrance _ _ x p hd, CarriedTransport.move_spread _ _ x p hd, ?_⟩
  have he := congrArg (CarriedTransport.move (CarriedCertificate.packetState h)
    (CarriedCertificate.packet_admitted h)) (projection_of_member h x p hd).2
  simpa only [CarriedTransport.move_add, CarriedTransport.move_quadrance,
    CarriedTransport.move_spread, CarriedTransport.move_one] using he

theorem solution_member (compact : Bool) (ρ : Nat → Nat) :
    ∃ source : (datum compact).State, ProofMember source ρ code formula := by
  obtain ⟨source, hs⟩ := (datum compact).nonempty
  exact ⟨source, (proofMember_iff _ _ _ _).2 ⟨hs, code_accepted⟩⟩

/-- Concrete existence and the complete original history need no extra source
admission or coefficient-truth premise. -/
theorem solution_member_history (compact : Bool) (ρ : Nat → Nat) :
    ∃ (source : (datum compact).State) (h : ProofMember source ρ code formula),
      Geometry.History (traceCertificatePacket source ρ code formula)
        ((fun n => (executionDatum compact).orbit n (traceCertificatePacket source ρ code formula)),
          fun _ => (Geometry.solution (Nat ⊕ Nat)).val.1 compact) ∧
      ∀ (n : Nat) (x p : Homogeneous) (hd : QuadranceSpread.PairDomain compact x p),
        CarriedCertificate.packetState (CarriedCertificate.member_at h n) =
            (executionDatum compact).orbit n (CarriedCertificate.packetState h) ∧
          ProjectionClaims (CarriedCertificate.packetState (CarriedCertificate.member_at h n))
            (CarriedCertificate.packet_admitted (CarriedCertificate.member_at h n)) x p hd := by
  obtain ⟨source, h⟩ := solution_member compact ρ
  exact ⟨source, h, MemberGeometry.packet_history h, fun n x p hd => projection_in_history h n x p hd⟩

end Concise.ProjectionSolution
