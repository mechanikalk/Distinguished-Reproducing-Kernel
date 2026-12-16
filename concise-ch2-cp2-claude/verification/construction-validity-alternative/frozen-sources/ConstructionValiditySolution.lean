import Concise.ConstructionValiditySemantics
import Concise.SignedIncidenceSolution

/-!
One checked packet contains the four arithmetic output formulas and coefficient
certificates for nonzero coordinates at every node of their literal incidence
trees. Soundness of any accepted code entails both the output identities and
the full recursive geometric validity predicates in the packet's own frame.

The internal sentence is a finite coefficient conjunction. Its interpretation
as geometric validity is proved in the existing complex/module model; this is
not a direct native encoding of the geometric Valid predicate. The scalar
interpretation, calibrated frame, Nat and the inherited packet semantics remain.
-/
noncomputable section
namespace Concise.ConstructionValiditySolution

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open SolutionMembership
open ProjectiveArithmetic.Construction

def validityCoreFormula : CubicCheckerCore.Formula :=
  .conj (.conj ConstructionValidityCore.additionFormula ConstructionValidityCore.multiplicationFormula)
    (.conj ConstructionValidityCore.negationFormula ConstructionValidityCore.subtractionFormula)

def validityCoreCertificate : CubicCheckerCore.Proof :=
  .conj (.conj ConstructionValidityCore.additionCertificate ConstructionValidityCore.multiplicationCertificate)
    (.conj ConstructionValidityCore.negationCertificate ConstructionValidityCore.subtractionCertificate)

theorem validityCore_accepted :
    CubicCheckerCore.check validityCoreCertificate validityCoreFormula = true :=
  CubicCheckerCore.check_of_infer _ _
    (CubicCheckerCore.infer_conj_of_infers
      (CubicCheckerCore.infer_conj_of_infers
        (of_decide_eq_true ConstructionValidityCore.addition_accepted)
        (of_decide_eq_true ConstructionValidityCore.multiplication_accepted))
      (CubicCheckerCore.infer_conj_of_infers
        (of_decide_eq_true ConstructionValidityCore.negation_accepted)
        (of_decide_eq_true ConstructionValidityCore.subtraction_accepted)))

def jointCoreFormula : CubicCheckerCore.Formula :=
  .conj SignedIncidenceSolution.jointCoreFormula validityCoreFormula

def jointCoreCertificate : CubicCheckerCore.Proof :=
  .conj SignedIncidenceSolution.jointCoreCertificate validityCoreCertificate

def jointFormula : NFormula := CubicCheckerBridge.sentence jointCoreFormula
def jointCode : Nat := ProductSolution.code jointCoreCertificate

theorem jointCore_accepted : CubicCheckerCore.check jointCoreCertificate jointCoreFormula = true :=
  CubicCheckerCore.check_of_infer _ _
    (CubicCheckerCore.infer_conj_of_infers
      (of_decide_eq_true SignedIncidenceSolution.jointCore_accepted)
      (of_decide_eq_true validityCore_accepted))

theorem jointCode_accepted : checkTraceProofCode jointCode (encodeNFormula jointFormula) = true :=
  ProductSolution.code_accepted jointCoreCertificate jointCoreFormula jointCore_accepted

/-- Arbitrary accepted codes supply formula truth, without using the fixed
certificate's acceptance or reconstructing a selected small-core proof. -/
theorem joint_formulas_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) :
    CubicCheckerCore.Holds SignedIncidenceSolution.jointCoreFormula ∧
      CubicCheckerCore.Holds validityCoreFormula :=
  (CubicCheckerBridge.sentence_meaning (fun _ => 0) jointCoreFormula).1
    (ConstructiveCertifiedSoundness.legacy_checked_sound code jointFormula h (fun _ => 0))

variable {compact : Bool} {Index : Type*}

/-- The same four geometric conclusions as before, with every node's validity
now obtained from the additional checked coefficient formulas. -/
theorem carried_coordinates_of_formulas
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x y : ℂ)
    (hout : CubicCheckerCore.Holds SignedIncidenceSolution.jointCoreFormula)
    (hvalid : CubicCheckerCore.Holds validityCoreFormula) :
    SignedIncidenceSolution.CarriedCoordinates s hs x y := by
  have hadd := CarriedArithmetic.carried_construction s hs
    (ProjectiveArithmetic.numberPoint x) (ProjectiveArithmetic.numberPoint y)
    ProjectiveArithmetic.addConstruction
    (ConstructionValiditySemantics.addition_of_formula x y hvalid.1.1)
  have hmul := CarriedArithmetic.carried_construction s hs
    (ProjectiveArithmetic.numberPoint x) (ProjectiveArithmetic.numberPoint y)
    ProjectiveArithmetic.mulConstruction
    (ConstructionValiditySemantics.multiplication_of_formula x y hvalid.1.2)
  have hneg := CarriedArithmetic.carried_construction s hs
    (ProjectiveArithmetic.numberPoint x) (ProjectiveArithmetic.numberPoint x)
    ProjectiveArithmetic.negConstruction
    (ConstructionValiditySemantics.negation_of_formula x x hvalid.2.1)
  have hsub := CarriedArithmetic.carried_construction s hs
    (ProjectiveArithmetic.numberPoint x) (ProjectiveArithmetic.numberPoint y)
    ProjectiveArithmetic.subConstruction
    (ConstructionValiditySemantics.subtraction_of_formula x y hvalid.2.2)
  have haout := hadd.2
  have hmout := hmul.2
  have hnout := hneg.2
  have hsout := hsub.2
  change ProjectiveArithmetic.Equivalent
    (CarriedArithmetic.stateEquiv s hs
      (eval (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.addConstruction)) _ at haout
  change ProjectiveArithmetic.Equivalent
    (CarriedArithmetic.stateEquiv s hs
      (eval (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.mulConstruction)) _ at hmout
  change ProjectiveArithmetic.Equivalent
    (CarriedArithmetic.stateEquiv s hs
      (eval (ProjectiveArithmetic.coordinates x x) ProjectiveArithmetic.negConstruction)) _ at hnout
  change ProjectiveArithmetic.Equivalent
    (CarriedArithmetic.stateEquiv s hs
      (eval (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.subConstruction)) _ at hsout
  rw [IncidenceCoordinates.addition_of_formula x y hout.1.1] at haout
  rw [IncidenceCoordinates.multiplication_of_formula x y hout.1.2] at hmout
  rw [IncidenceNegSubCoordinates.negation_of_formula x x hout.2.1] at hnout
  rw [IncidenceNegSubCoordinates.subtraction_of_formula x y hout.2.2] at hsout
  exact ⟨⟨⟨hadd.1, haout⟩, ⟨hmul.1, hmout⟩⟩, ⟨hneg.1, hnout⟩, ⟨hsub.1, hsout⟩⟩

theorem carried_coordinates_of_accepted
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (code : Nat) (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    SignedIncidenceSolution.CarriedCoordinates s hs x y :=
  carried_coordinates_of_formulas s hs x y
    (joint_formulas_of_accepted code h).1 (joint_formulas_of_accepted code h).2

variable {source : (datum compact).State} {ρ : Nat → Nat} {code : Nat}

/-- Coordinates are read from the actual stored-register quotient points. -/
def storedCoordinate (h : ProofMember source ρ code jointFormula) (j : Nat) : ℂ :=
  CarriedInterpretation.readout (CarriedCertificate.packetState h)
    (CarriedCertificate.packet_admitted h) (StoredFactorTransport.packetValues h j)

theorem storedCoordinate_eq_origin (h : ProofMember source ρ code jointFormula) (j : Nat) :
    storedCoordinate h j = readOrigin ((CarriedCertificate.packetState h).content (.inr (j + 2))) :=
  StoredFactorTransport.registerValues_readout
    (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h) j

theorem storedCoordinate_eq_nat (h : ProofMember source ρ code jointFormula) (j : Nat) :
    storedCoordinate h j = (ρ j : ℂ) := StoredFactorTransport.packetValues_readout h j

theorem stored_section (h : ProofMember source ρ code jointFormula) (j : Nat) :
    (CarriedCertificate.packetState h).content (.inr (j + 2)) = naturalSection compact (ρ j) :=
  traceCertificatePacket_valuation source ρ code jointFormula j

/-- The canonical input used in the construction represents the actual stored
register point in this same packet's carried projective quotient. -/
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

theorem coordinates_of_member (h : ProofMember source ρ code jointFormula) (i j : Nat) :
    SignedIncidenceSolution.CarriedCoordinates
      (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
      (storedCoordinate h i) (storedCoordinate h j) :=
  carried_coordinates_of_accepted (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
    code (SolutionMembership.proofMember_checked h) (storedCoordinate h i) (storedCoordinate h j)

/-- The original orbit, register sections, readouts, and all four valid output
constructions persist together at each packet in its complete history. -/
def HistoryCoordinates (h : ProofMember source ρ code jointFormula) (n i j : Nat) : Prop :=
  let hn := CarriedCertificate.member_at h n
  CarriedCertificate.packetState hn =
      (executionDatum compact).orbit n (CarriedCertificate.packetState h) ∧
    (CarriedCertificate.packetState hn).content (.inr (i + 2)) = naturalSection compact (ρ i) ∧
    (CarriedCertificate.packetState hn).content (.inr (j + 2)) = naturalSection compact (ρ j) ∧
    storedCoordinate hn i = readOrigin ((CarriedCertificate.packetState hn).content (.inr (i + 2))) ∧
    storedCoordinate hn j = readOrigin ((CarriedCertificate.packetState hn).content (.inr (j + 2))) ∧
    storedCoordinate hn i = (ρ i : ℂ) ∧
    storedCoordinate hn j = (ρ j : ℂ) ∧
    SignedIncidenceSolution.CarriedCoordinates
      (CarriedCertificate.packetState hn) (CarriedCertificate.packet_admitted hn)
      (storedCoordinate hn i) (storedCoordinate hn j)

theorem coordinates_in_history (h : ProofMember source ρ code jointFormula) (n i j : Nat) :
    HistoryCoordinates h n i j :=
  ⟨CarriedCertificate.packet_at_eq_orbit h n,
    stored_section (CarriedCertificate.member_at h n) i,
    stored_section (CarriedCertificate.member_at h n) j,
    storedCoordinate_eq_origin (CarriedCertificate.member_at h n) i,
    storedCoordinate_eq_origin (CarriedCertificate.member_at h n) j,
    storedCoordinate_eq_nat (CarriedCertificate.member_at h n) i,
    storedCoordinate_eq_nat (CarriedCertificate.member_at h n) j,
    coordinates_of_member (CarriedCertificate.member_at h n) i j⟩

theorem solution_member (compact : Bool) (ρ : Nat → Nat) :
    ∃ source : (datum compact).State, ProofMember source ρ jointCode jointFormula := by
  obtain ⟨source, hs⟩ := (datum compact).nonempty
  exact ⟨source, (proofMember_iff source ρ jointCode jointFormula).2 ⟨hs, jointCode_accepted⟩⟩

theorem solution_member_history (compact : Bool) (ρ : Nat → Nat) :
    ∃ (source : (datum compact).State) (h : ProofMember source ρ jointCode jointFormula),
      Geometry.History (traceCertificatePacket source ρ jointCode jointFormula)
        ((fun n => (executionDatum compact).orbit n (traceCertificatePacket source ρ jointCode jointFormula)),
          fun _ => (Geometry.solution (Nat ⊕ Nat)).val.1 compact) ∧
      ∀ n i j, HistoryCoordinates h n i j := by
  obtain ⟨source, h⟩ := solution_member compact ρ
  exact ⟨source, h, MemberGeometry.packet_history h, fun n i j => coordinates_in_history h n i j⟩

end Concise.ConstructionValiditySolution
