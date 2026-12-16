import Concise.IncidenceNegSubCoordinates
import Concise.IncidenceValidity
import Concise.IncidenceSolution

/-!
Four exact finite coefficient claims (+, multiplication, negation, subtraction)
share one native sentence, one accepted code and one actual admitted packet.
An arbitrary accepted inherited code gives formula truth; generic coordinate
semantics and carried-construction covariance then give the actual outputs.
The generic implications never use the fixed certificates or pre-existing
arithmetic coordinate/readout theorems.

The scalar inputs are read from the packet's actual valuation sections. The
combined existence/history endpoint retains the original execution orbit and
identifies the actual stored sections as well as their scalar readouts.
Raw coordinate theorems quantify over arbitrary complex inputs; these packet
inputs are proved to be the complex casts of its original Nat valuation.
Only finite coefficient formulas are internal certificates: complex-field
interpretation, node validity and geometric transport remain semantic proofs.
The calibrated full projective extension is used on both signed faces, with
no claim of arithmetic closure inside the CH2 ball or foundation elimination.
-/

noncomputable section
namespace Concise.SignedIncidenceSolution

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open SolutionMembership
open ProjectiveArithmetic.Construction

/-- All four coefficient claims share one exact conjunction. -/
def jointCoreFormula : CubicCheckerCore.Formula :=
  .conj (.conj IncidenceCertificateCore.additionFormula IncidenceCertificateCore.multiplicationFormula)
    (.conj IncidenceNegSubCore.negationFormula IncidenceNegSubCore.subtractionFormula)

def jointCoreCertificate : CubicCheckerCore.Proof :=
  .conj (.conj IncidenceCertificateCore.additionCertificate IncidenceCertificateCore.multiplicationCertificate)
    (.conj IncidenceNegSubCore.negationCertificate IncidenceNegSubCore.subtractionCertificate)

def jointFormula : NFormula := CubicCheckerBridge.sentence jointCoreFormula
def jointCode : Nat := ProductSolution.code jointCoreCertificate

theorem jointCore_accepted : CubicCheckerCore.check jointCoreCertificate jointCoreFormula = true :=
  CubicCheckerCore.check_of_infer _ _
    (CubicCheckerCore.infer_conj_of_infers
      (CubicCheckerCore.infer_conj_of_infers
        (of_decide_eq_true IncidenceCertificateCore.addition_accepted)
        (of_decide_eq_true IncidenceCertificateCore.multiplication_accepted))
      (CubicCheckerCore.infer_conj_of_infers
        (of_decide_eq_true IncidenceNegSubCore.negation_accepted)
        (of_decide_eq_true IncidenceNegSubCore.subtraction_accepted)))

theorem jointCode_accepted : checkTraceProofCode jointCode (encodeNFormula jointFormula) = true :=
  ProductSolution.code_accepted jointCoreCertificate jointCoreFormula jointCore_accepted

/-- Soundness of any accepted inherited code supplies all four truths. No
reconstruction into a selected core proof tree or concrete acceptance is used. -/
theorem joint_formulas_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) :
    CubicCheckerCore.Holds IncidenceCertificateCore.additionFormula ∧
      CubicCheckerCore.Holds IncidenceCertificateCore.multiplicationFormula ∧
      CubicCheckerCore.Holds IncidenceNegSubCore.negationFormula ∧
      CubicCheckerCore.Holds IncidenceNegSubCore.subtractionFormula := by
  have ht := (CubicCheckerBridge.sentence_meaning (fun _ => 0) jointCoreFormula).1
    (ConstructiveCertifiedSoundness.legacy_checked_sound code jointFormula h (fun _ => 0))
  exact ⟨ht.1.1, ht.1.2, ht.2.1, ht.2.2⟩

theorem addition_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    eval (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.addConstruction =
      ProjectiveArithmetic.numberPoint (x + y) :=
  IncidenceCoordinates.addition_of_formula x y (joint_formulas_of_accepted code h).1

theorem multiplication_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    eval (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.mulConstruction =
      ProjectiveArithmetic.numberPoint (x * y) :=
  IncidenceCoordinates.multiplication_of_formula x y (joint_formulas_of_accepted code h).2.1

theorem negation_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    eval (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.negConstruction =
      ProjectiveArithmetic.numberPoint (-x) :=
  IncidenceNegSubCoordinates.negation_of_formula x y (joint_formulas_of_accepted code h).2.2.1

theorem subtraction_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    eval (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.subConstruction =
      ProjectiveArithmetic.numberPoint (x - y) :=
  IncidenceNegSubCoordinates.subtraction_of_formula x y (joint_formulas_of_accepted code h).2.2.2

variable {compact : Bool} {Index : Type*}

/-- The existing add/multiply claims plus actual unary negation and binary
subtraction, each with validity of its entire actual incidence tree. -/
def CarriedCoordinates (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x y : ℂ) : Prop :=
  let E := CarriedArithmetic.stateEquiv s hs
  let p := E (ProjectiveArithmetic.numberPoint x)
  let q := E (ProjectiveArithmetic.numberPoint y)
  IncidenceSolution.CarriedCoordinates s hs x y ∧
    (Valid (CarriedArithmetic.stateFrame s hs p p) ProjectiveArithmetic.negConstruction ∧
      ProjectiveArithmetic.Equivalent (E (ProjectiveArithmetic.numberPoint (-x)))
        (CarriedArithmetic.stateNeg s hs p)) ∧
    (Valid (CarriedArithmetic.stateFrame s hs p q) ProjectiveArithmetic.subConstruction ∧
      ProjectiveArithmetic.Equivalent (E (ProjectiveArithmetic.numberPoint (x - y)))
        (CarriedArithmetic.stateSub s hs p q))

theorem carried_coordinates_of_formulas
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x y : ℂ)
    (ha : CubicCheckerCore.Holds IncidenceCertificateCore.additionFormula)
    (hm : CubicCheckerCore.Holds IncidenceCertificateCore.multiplicationFormula)
    (hn : CubicCheckerCore.Holds IncidenceNegSubCore.negationFormula)
    (hd : CubicCheckerCore.Holds IncidenceNegSubCore.subtractionFormula) :
    CarriedCoordinates s hs x y := by
  have hneg := CarriedArithmetic.carried_construction s hs
    (ProjectiveArithmetic.numberPoint x) (ProjectiveArithmetic.numberPoint x)
    ProjectiveArithmetic.negConstruction (IncidenceValidity.negation_of_formula x x hn)
  have hsub := CarriedArithmetic.carried_construction s hs
    (ProjectiveArithmetic.numberPoint x) (ProjectiveArithmetic.numberPoint y)
    ProjectiveArithmetic.subConstruction (IncidenceValidity.subtraction_of_formula x y hd)
  have hnout := hneg.2
  have hdout := hsub.2
  change ProjectiveArithmetic.Equivalent
    (CarriedArithmetic.stateEquiv s hs
      (eval (ProjectiveArithmetic.coordinates x x) ProjectiveArithmetic.negConstruction)) _ at hnout
  change ProjectiveArithmetic.Equivalent
    (CarriedArithmetic.stateEquiv s hs
      (eval (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.subConstruction)) _ at hdout
  rw [IncidenceNegSubCoordinates.negation_of_formula x x hn] at hnout
  rw [IncidenceNegSubCoordinates.subtraction_of_formula x y hd] at hdout
  exact ⟨IncidenceSolution.carried_coordinates_of_formulas s hs x y ha hm,
    ⟨hneg.1, hnout⟩, ⟨hsub.1, hdout⟩⟩

theorem carried_coordinates_of_accepted
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (code : Nat) (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    CarriedCoordinates s hs x y := by
  obtain ⟨ha, hm, hn, hd⟩ := joint_formulas_of_accepted code h
  exact carried_coordinates_of_formulas s hs x y ha hm hn hd

variable {source : (datum compact).State} {ρ : Nat → Nat} {code : Nat}

/-- These inputs are actual register readouts, not Nat casts by definition. -/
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

/-- The standard representative used in the coordinate theorem represents
precisely the actual stored-register point in the packet's carried quotient. -/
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
    CarriedCoordinates (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
      (storedCoordinate h i) (storedCoordinate h j) :=
  carried_coordinates_of_accepted (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
    code (SolutionMembership.proofMember_checked h) (storedCoordinate h i) (storedCoordinate h j)

/-- Exact orbit, actual stored sections and readouts, and all four coordinate
claims at this packet. The original valuation is retained at every time. -/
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
    CarriedCoordinates (CarriedCertificate.packetState hn) (CarriedCertificate.packet_admitted hn)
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

/-- One constructed four-claim member follows the original complete history,
with no extra source admission or certificate truth premise. -/
theorem solution_member_history (compact : Bool) (ρ : Nat → Nat) :
    ∃ (source : (datum compact).State) (h : ProofMember source ρ jointCode jointFormula),
      Geometry.History (traceCertificatePacket source ρ jointCode jointFormula)
        ((fun n => (executionDatum compact).orbit n (traceCertificatePacket source ρ jointCode jointFormula)),
          fun _ => (Geometry.solution (Nat ⊕ Nat)).val.1 compact) ∧
      ∀ n i j, HistoryCoordinates h n i j := by
  obtain ⟨source, h⟩ := solution_member compact ρ
  exact ⟨source, h, MemberGeometry.packet_history h, fun n i j => coordinates_in_history h n i j⟩

end Concise.SignedIncidenceSolution
