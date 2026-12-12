import Concise.IncidenceCoordinates
import Concise.IncidenceValidity
import Concise.StoredFactorTransport
import Concise.ProductSolution

/-!
The exact addition and multiplication incidence coefficient certificates are
stored in one sentence of the unchanged inherited TraceProof calculus.
Any accepted inherited code for that sentence supplies coefficient truth by
checker soundness and sentence semantics. No claim decodes every accepted
inherited proof into a proof of the smaller core calculus.

Those supplied coefficient equalities determine the actual join/meet coordinate
outputs. Generic carried-frame covariance then recovers the identities in the
same admitted packet. Member-level input scalar coordinates are read from its actual
valuation register sections, through StoredFactorTransport. The constructed
member and its full original history discharge concrete certificate acceptance
separately from these arbitrary-code semantic theorems.

Only the finite coefficient formulas are internally certified. Nondegeneracy,
field interpretation and geometric covariance remain Lean semantic bridges in
the existing complex/module model with its phased carried-vector calibration.
The construction uses the full projective extension, and this module does not
turn the entire geometric statements into internal TraceProof certificates.
-/

noncomputable section
namespace Concise.IncidenceSolution

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open SolutionMembership
open ProjectiveArithmetic (H)
open ProjectiveArithmetic.Construction

/-- The exact two finite coefficient claims, with no geometric truth field. -/
def jointCoreFormula : CubicCheckerCore.Formula :=
  .conj IncidenceCertificateCore.additionFormula IncidenceCertificateCore.multiplicationFormula

def jointCoreCertificate : CubicCheckerCore.Proof :=
  .conj IncidenceCertificateCore.additionCertificate IncidenceCertificateCore.multiplicationCertificate

def jointFormula : NFormula := CubicCheckerBridge.sentence jointCoreFormula
def jointCode : Nat := ProductSolution.code jointCoreCertificate

/-- Both component checks are actual computations in the small core checker. -/
theorem jointCore_accepted : CubicCheckerCore.check jointCoreCertificate jointCoreFormula = true :=
  CubicCheckerCore.check_of_infer _ _
    (CubicCheckerCore.infer_conj_of_infers
      (of_decide_eq_true IncidenceCertificateCore.addition_accepted)
      (of_decide_eq_true IncidenceCertificateCore.multiplication_accepted))

theorem jointCode_accepted : checkTraceProofCode jointCode (encodeNFormula jointFormula) = true :=
  ProductSolution.code_accepted jointCoreCertificate jointCoreFormula jointCore_accepted

/-- An arbitrary accepted inherited code supplies the core formula's truth;
this implication does not reconstruct a core proof or use the concrete code. -/
theorem joint_formulas_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) :
    CubicCheckerCore.Holds IncidenceCertificateCore.additionFormula ∧
      CubicCheckerCore.Holds IncidenceCertificateCore.multiplicationFormula :=
  (CubicCheckerBridge.sentence_meaning (fun _ => 0) jointCoreFormula).1
    (ConstructiveCertifiedSoundness.legacy_checked_sound code jointFormula h (fun _ => 0))

theorem addition_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    eval (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.addConstruction =
      ProjectiveArithmetic.numberPoint (x + y) :=
  IncidenceCoordinates.addition_of_formula x y (joint_formulas_of_accepted code h).1

theorem multiplication_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    eval (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.mulConstruction =
      ProjectiveArithmetic.numberPoint (x * y) :=
  IncidenceCoordinates.multiplication_of_formula x y (joint_formulas_of_accepted code h).2

variable {compact : Bool} {Index : Type*}

/-- Actual carried outputs together with validity of every incidence node. -/
def CarriedCoordinates (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x y : ℂ) : Prop :=
  let E := CarriedArithmetic.stateEquiv s hs
  let ρ := CarriedArithmetic.stateFrame s hs
    (E (ProjectiveArithmetic.numberPoint x)) (E (ProjectiveArithmetic.numberPoint y))
  (Valid ρ ProjectiveArithmetic.addConstruction ∧
    ProjectiveArithmetic.Equivalent (E (ProjectiveArithmetic.numberPoint (x + y)))
      (CarriedArithmetic.stateAdd s hs (E (ProjectiveArithmetic.numberPoint x))
        (E (ProjectiveArithmetic.numberPoint y)))) ∧
  (Valid ρ ProjectiveArithmetic.mulConstruction ∧
    ProjectiveArithmetic.Equivalent (E (ProjectiveArithmetic.numberPoint (x * y)))
      (CarriedArithmetic.stateMul s hs (E (ProjectiveArithmetic.numberPoint x))
        (E (ProjectiveArithmetic.numberPoint y))))

/-- Generic covariance transports the identities supplied by this formula
truth. The already-certified PA coordinate theorems are not used here. -/
theorem carried_coordinates_of_formulas
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x y : ℂ)
    (ha : CubicCheckerCore.Holds IncidenceCertificateCore.additionFormula)
    (hm : CubicCheckerCore.Holds IncidenceCertificateCore.multiplicationFormula) :
    CarriedCoordinates s hs x y := by
  have hadd := CarriedArithmetic.carried_construction s hs
    (ProjectiveArithmetic.numberPoint x) (ProjectiveArithmetic.numberPoint y)
    ProjectiveArithmetic.addConstruction (IncidenceValidity.addition_of_formula x y ha)
  have hmul := CarriedArithmetic.carried_construction s hs
    (ProjectiveArithmetic.numberPoint x) (ProjectiveArithmetic.numberPoint y)
    ProjectiveArithmetic.mulConstruction (IncidenceValidity.multiplication_of_formula x y hm)
  have haout := hadd.2
  have hmout := hmul.2
  change ProjectiveArithmetic.Equivalent
    (CarriedArithmetic.stateEquiv s hs
      (eval (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.addConstruction)) _ at haout
  change ProjectiveArithmetic.Equivalent
    (CarriedArithmetic.stateEquiv s hs
      (eval (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.mulConstruction)) _ at hmout
  rw [IncidenceCoordinates.addition_of_formula x y ha] at haout
  rw [IncidenceCoordinates.multiplication_of_formula x y hm] at hmout
  exact ⟨⟨hadd.1, haout⟩, ⟨hmul.1, hmout⟩⟩

theorem carried_coordinates_of_accepted
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (code : Nat) (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    CarriedCoordinates s hs x y :=
  carried_coordinates_of_formulas s hs x y
    (joint_formulas_of_accepted code h).1 (joint_formulas_of_accepted code h).2

variable {source : (datum compact).State} {ρ : Nat → Nat} {code : Nat}

/-- Scalar coordinates are read out from the packet's actual register points. -/
def storedCoordinate (h : ProofMember source ρ code jointFormula) (j : Nat) : ℂ :=
  CarriedInterpretation.readout (CarriedCertificate.packetState h)
    (CarriedCertificate.packet_admitted h) (StoredFactorTransport.packetValues h j)

theorem storedCoordinate_eq_origin (h : ProofMember source ρ code jointFormula) (j : Nat) :
    storedCoordinate h j = readOrigin ((CarriedCertificate.packetState h).content (.inr (j + 2))) :=
  StoredFactorTransport.registerValues_readout
    (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h) j

theorem storedCoordinate_eq_nat (h : ProofMember source ρ code jointFormula) (j : Nat) :
    storedCoordinate h j = (ρ j : ℂ) := StoredFactorTransport.packetValues_readout h j

/-- The representative used by the incidence claim is precisely the canonical
representative of the actual stored-register point, modulo the same quotient. -/
theorem stored_point_class (h : ProofMember source ρ code jointFormula) (j : Nat) :
    CarriedInterpretation.classOf (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
      (CarriedInterpretation.fromNumber (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
        ⟨ProjectiveArithmetic.numberPoint (storedCoordinate h j), by
          simp [ProjectiveArithmetic.numberPoint]⟩) = StoredFactorTransport.packetValues h j := by
  apply CarriedInterpretation.readout_injective
    (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
  rw [CarriedInterpretation.readout_classOf, CarriedInterpretation.toNumber_fromNumber]
  simp only [ProjectiveArithmetic.readout, ProjectiveArithmetic.numberPoint,
    Matrix.cons_val_zero, Matrix.cons_val_one, div_one]
  rfl

/-- Any member for this exact coefficient conjunction entails the actual
carried coordinate outputs at its actual stored scalar-origin values. -/
theorem coordinates_of_member (h : ProofMember source ρ code jointFormula) (i j : Nat) :
    CarriedCoordinates (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
      (storedCoordinate h i) (storedCoordinate h j) :=
  carried_coordinates_of_accepted (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
    code (SolutionMembership.proofMember_checked h) (storedCoordinate h i) (storedCoordinate h j)

/-- The same accepted coefficient code is interpreted at each packet in the
original execution orbit, with its original valuation register entries. -/
theorem coordinates_in_history (h : ProofMember source ρ code jointFormula) (n i j : Nat) :
    CarriedCertificate.packetState (CarriedCertificate.member_at h n) =
        (executionDatum compact).orbit n (CarriedCertificate.packetState h) ∧
      storedCoordinate (CarriedCertificate.member_at h n) i = (ρ i : ℂ) ∧
      storedCoordinate (CarriedCertificate.member_at h n) j = (ρ j : ℂ) ∧
      CarriedCoordinates
        (CarriedCertificate.packetState (CarriedCertificate.member_at h n))
        (CarriedCertificate.packet_admitted (CarriedCertificate.member_at h n))
        (storedCoordinate (CarriedCertificate.member_at h n) i)
        (storedCoordinate (CarriedCertificate.member_at h n) j) :=
  ⟨CarriedCertificate.packet_at_eq_orbit h n,
    storedCoordinate_eq_nat (CarriedCertificate.member_at h n) i,
    storedCoordinate_eq_nat (CarriedCertificate.member_at h n) j,
    coordinates_of_member (CarriedCertificate.member_at h n) i j⟩

/-- Concrete acceptance and the existing signed realization provide a member;
no admitted source is supplied as an additional premise. -/
theorem solution_member (compact : Bool) (ρ : Nat → Nat) :
    ∃ source : (datum compact).State, ProofMember source ρ jointCode jointFormula := by
  obtain ⟨source, hs⟩ := (datum compact).nonempty
  exact ⟨source, (proofMember_iff source ρ jointCode jointFormula).2 ⟨hs, jointCode_accepted⟩⟩

theorem solution_member_history (compact : Bool) (ρ : Nat → Nat) :
    ∃ (source : (datum compact).State) (h : ProofMember source ρ jointCode jointFormula),
      Geometry.History (traceCertificatePacket source ρ jointCode jointFormula)
        ((fun n => (executionDatum compact).orbit n (traceCertificatePacket source ρ jointCode jointFormula)),
          fun _ => (Geometry.solution (Nat ⊕ Nat)).val.1 compact) ∧
      ∀ n i j,
        CarriedCertificate.packetState (CarriedCertificate.member_at h n) =
            (executionDatum compact).orbit n (CarriedCertificate.packetState h) ∧
          storedCoordinate (CarriedCertificate.member_at h n) i = (ρ i : ℂ) ∧
          storedCoordinate (CarriedCertificate.member_at h n) j = (ρ j : ℂ) ∧
          CarriedCoordinates
            (CarriedCertificate.packetState (CarriedCertificate.member_at h n))
            (CarriedCertificate.packet_admitted (CarriedCertificate.member_at h n))
            (storedCoordinate (CarriedCertificate.member_at h n) i)
            (storedCoordinate (CarriedCertificate.member_at h n) j) := by
  obtain ⟨source, h⟩ := solution_member compact ρ
  exact ⟨source, h, MemberGeometry.packet_history h, fun n i j => coordinates_in_history h n i j⟩

end Concise.IncidenceSolution
