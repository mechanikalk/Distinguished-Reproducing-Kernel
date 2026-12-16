import Concise.IncidenceReciprocalCoordinates
import Concise.IncidenceValidity
import Concise.SignedIncidenceSolution

/-!
Six finite coefficient claims share one native sentence and one actual packet:
addition, multiplication, negation, subtraction, reciprocal and division.
Any accepted inherited code supplies coefficient truth; actual incidence
covariance then interprets that truth in the packet's admitted carried frame.
The operation data remains literal join/meet evaluation.

The last two claims concern homogeneous polynomial outputs [x,1,0] and [y,x,0].
Reciprocal incidence is valid even at zero, where it outputs affine infinity.
Normalized finite reciprocal requires x≠0, and valid finite division requires
y≠0. The raw 0/0 polynomial value is zero and is not a projective point.
Complex inverse/division occurs only in model comparisons after these guards.
No arbitrary semiring inverse or internal proof of Hermitian/module geometry is
claimed. Calibration, the complex field, and the full projective extension remain.

Stored scalar inputs are read from the actual packet's valuation sections; the
history theorem retains those sections, their origin readouts, and the original
execution orbit. These register inputs are Nat casts, while generic coordinate
semantics quantify over all complex inputs. Existing four-claim packets remain
unchanged.
-/
noncomputable section
namespace Concise.FieldIncidenceSolution

open Matrix
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open SolutionMembership
open ProjectiveArithmetic.Construction

/-- The existing four claims and both field-operation coefficient claims. -/
def jointCoreFormula : CubicCheckerCore.Formula :=
  .conj SignedIncidenceSolution.jointCoreFormula
    (.conj IncidenceReciprocalCore.reciprocalFormula IncidenceReciprocalCore.divisionFormula)

def jointCoreCertificate : CubicCheckerCore.Proof :=
  .conj SignedIncidenceSolution.jointCoreCertificate
    (.conj IncidenceReciprocalCore.reciprocalCertificate IncidenceReciprocalCore.divisionCertificate)

def jointFormula : NFormula := CubicCheckerBridge.sentence jointCoreFormula
def jointCode : Nat := ProductSolution.code jointCoreCertificate

theorem jointCore_accepted : CubicCheckerCore.check jointCoreCertificate jointCoreFormula = true :=
  CubicCheckerCore.check_of_infer _ _
    (CubicCheckerCore.infer_conj_of_infers
      (of_decide_eq_true SignedIncidenceSolution.jointCore_accepted)
      (CubicCheckerCore.infer_conj_of_infers
        (of_decide_eq_true IncidenceReciprocalCore.reciprocal_accepted)
        (of_decide_eq_true IncidenceReciprocalCore.division_accepted)))

theorem jointCode_accepted : checkTraceProofCode jointCode (encodeNFormula jointFormula) = true :=
  ProductSolution.code_accepted jointCoreCertificate jointCoreFormula jointCore_accepted

/-- No core-proof decoder or fixed-code acceptance is a premise of soundness. -/
theorem joint_formulas_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) :
    CubicCheckerCore.Holds SignedIncidenceSolution.jointCoreFormula ∧
      CubicCheckerCore.Holds IncidenceReciprocalCore.reciprocalFormula ∧
      CubicCheckerCore.Holds IncidenceReciprocalCore.divisionFormula :=
  (CubicCheckerBridge.sentence_meaning (fun _ => 0) jointCoreFormula).1
    (ConstructiveCertifiedSoundness.legacy_checked_sound code jointFormula h (fun _ => 0))

theorem reciprocal_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    eval (ProjectiveArithmetic.coordinates x y) ProjectiveReciprocal.reciprocalConstruction =
      ![x, 1, 0] :=
  IncidenceReciprocalCoordinates.reciprocal_of_formula x y (joint_formulas_of_accepted code h).2.1

theorem division_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    eval (ProjectiveArithmetic.coordinates x y) ProjectiveReciprocal.divisionConstruction =
      ![y, x, 0] :=
  IncidenceReciprocalCoordinates.division_of_formula x y (joint_formulas_of_accepted code h).2.2

theorem reciprocal_finite_iff_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    (eval (ProjectiveArithmetic.coordinates x y) ProjectiveReciprocal.reciprocalConstruction 0 ≠ 0 ∧
      eval (ProjectiveArithmetic.coordinates x y) ProjectiveReciprocal.reciprocalConstruction 2 = 0) ↔
      x ≠ 0 :=
  IncidenceReciprocalCoordinates.reciprocal_finite_iff_of_formula x y
    (joint_formulas_of_accepted code h).2.1

theorem division_finite_iff_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    (eval (ProjectiveArithmetic.coordinates x y) ProjectiveReciprocal.divisionConstruction 0 ≠ 0 ∧
      eval (ProjectiveArithmetic.coordinates x y) ProjectiveReciprocal.divisionConstruction 2 = 0) ↔
      y ≠ 0 :=
  IncidenceReciprocalCoordinates.division_finite_iff_of_formula x y
    (joint_formulas_of_accepted code h).2.2

theorem reciprocal_zero_infinity_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (y : ℂ) :
    eval (ProjectiveArithmetic.coordinates 0 y) ProjectiveReciprocal.reciprocalConstruction =
      eval (ProjectiveArithmetic.coordinates 0 y) ProjectiveArithmetic.X :=
  IncidenceReciprocalCoordinates.reciprocal_zero_infinity_of_formula y
    (joint_formulas_of_accepted code h).2.1

/-- This is a raw polynomial value, with no claim of projective definedness. -/
theorem division_origin_zero_of_accepted (code : Nat)
    (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) :
    eval (ProjectiveArithmetic.coordinates 0 0) ProjectiveReciprocal.divisionConstruction = 0 :=
  IncidenceReciprocalCoordinates.division_origin_zero_of_formula
    (joint_formulas_of_accepted code h).2.2

variable {compact : Bool} {Index : Type*}

/-- The actual reciprocal data is evaluated in the admitted state's frame. -/
def stateReciprocal (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (p : ProjectiveArithmetic.H) : ProjectiveArithmetic.H :=
  eval (CarriedArithmetic.stateFrame s hs p p) ProjectiveReciprocal.reciprocalConstruction

def stateDivision (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (p q : ProjectiveArithmetic.H) : ProjectiveArithmetic.H :=
  eval (CarriedArithmetic.stateFrame s hs p q) ProjectiveReciprocal.divisionConstruction

/-- Literal data identification with the existing carried division operation.
This wrapper is separate from the generic accepted-code derivations below. -/
theorem stateDivision_eq_representativeDivision
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (p q : CarriedInterpretation.Representative s hs)
    (hq : ProjectiveArithmetic.readout (CarriedInterpretation.toNumber s hs q) ≠ 0) :
    stateDivision s hs p.val q.val =
      (CarriedInterpretation.representativeDivision s hs p q hq).val := rfl

/-- Finiteness is measured in the same actual carried calibration. -/
def StateFinite (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (v : ProjectiveArithmetic.H) : Prop :=
  (CarriedArithmetic.stateEquiv s hs).symm v 0 ≠ 0 ∧
    (CarriedArithmetic.stateEquiv s hs).symm v 2 = 0

theorem map_equivalent (E : ProjectiveArithmetic.H ≃ₗ[ℂ] ProjectiveArithmetic.H)
    {p q : ProjectiveArithmetic.H} (h : ProjectiveArithmetic.Equivalent p q) :
    ProjectiveArithmetic.Equivalent (E p) (E q) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, E.map_smul c p⟩

theorem state_finite_of_equivalent
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    {a : ℂ} {v : ProjectiveArithmetic.H}
    (h : ProjectiveArithmetic.Equivalent
      (CarriedArithmetic.stateEquiv s hs (ProjectiveArithmetic.numberPoint a)) v) :
    StateFinite s hs v := by
  have he := map_equivalent (CarriedArithmetic.stateEquiv s hs).symm h
  simp only [LinearEquiv.symm_apply_apply] at he
  exact ProjectiveArithmetic.finite_of_equivalent he

/-- Raw reciprocal is valid for every finite input; its normalized comparison
is conditional on the exact nonzero input, never on a nonzero output assumption. -/
def ReciprocalCoordinates (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x : ℂ) : Prop :=
  let E := CarriedArithmetic.stateEquiv s hs
  let p := E (ProjectiveArithmetic.numberPoint x)
  Valid (CarriedArithmetic.stateFrame s hs p p) ProjectiveReciprocal.reciprocalConstruction ∧
    ProjectiveArithmetic.Equivalent (E ![x, 1, 0]) (stateReciprocal s hs p) ∧
    (StateFinite s hs (stateReciprocal s hs p) ↔ x ≠ 0) ∧
    (x ≠ 0 → ProjectiveArithmetic.Equivalent
      (E (ProjectiveArithmetic.numberPoint x⁻¹)) (stateReciprocal s hs p))

def DivisionCoordinates (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x y : ℂ) : Prop :=
  let E := CarriedArithmetic.stateEquiv s hs
  let p := E (ProjectiveArithmetic.numberPoint x)
  let q := E (ProjectiveArithmetic.numberPoint y)
  Valid (CarriedArithmetic.stateFrame s hs p q) ProjectiveReciprocal.divisionConstruction ∧
    ProjectiveArithmetic.Equivalent (E ![y, x, 0]) (stateDivision s hs p q) ∧
    StateFinite s hs (stateDivision s hs p q) ∧
    ProjectiveArithmetic.Equivalent
      (E (ProjectiveArithmetic.numberPoint (x / y))) (stateDivision s hs p q)

theorem carried_reciprocal_of_formula
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x : ℂ)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCore.reciprocalFormula) :
    ReciprocalCoordinates s hs x := by
  have hc := CarriedArithmetic.carried_construction s hs
    (ProjectiveArithmetic.numberPoint x) (ProjectiveArithmetic.numberPoint x)
    ProjectiveReciprocal.reciprocalConstruction (IncidenceValidity.reciprocal_of_formula x x h)
  have raw := hc.2
  change ProjectiveArithmetic.Equivalent
    (CarriedArithmetic.stateEquiv s hs
      (eval (ProjectiveArithmetic.coordinates x x) ProjectiveReciprocal.reciprocalConstruction))
    (stateReciprocal s hs (CarriedArithmetic.stateEquiv s hs (ProjectiveArithmetic.numberPoint x))) at raw
  have normed : x ≠ 0 → ProjectiveArithmetic.Equivalent
      (CarriedArithmetic.stateEquiv s hs (ProjectiveArithmetic.numberPoint x⁻¹))
      (stateReciprocal s hs (CarriedArithmetic.stateEquiv s hs (ProjectiveArithmetic.numberPoint x))) := by
    intro hx
    exact ProjectiveArithmetic.equivalent_trans
      (map_equivalent (CarriedArithmetic.stateEquiv s hs)
        (IncidenceReciprocalCoordinates.reciprocal_normalized_of_formula x x hx h)) raw
  rw [IncidenceReciprocalCoordinates.reciprocal_of_formula x x h] at raw
  refine ⟨hc.1, raw, ?_, normed⟩
  obtain ⟨c, hc0, he⟩ := raw
  unfold StateFinite
  rw [he, map_smul, LinearEquiv.symm_apply_apply]
  simp [Pi.smul_apply, smul_eq_mul, hc0]

theorem carried_division_of_formula
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x y : ℂ) (hy : y ≠ 0)
    (h : CubicCheckerCore.Holds IncidenceReciprocalCore.divisionFormula) :
    DivisionCoordinates s hs x y := by
  have hc := CarriedArithmetic.carried_construction s hs
    (ProjectiveArithmetic.numberPoint x) (ProjectiveArithmetic.numberPoint y)
    ProjectiveReciprocal.divisionConstruction (IncidenceValidity.division_of_formula x y hy h)
  have raw := hc.2
  change ProjectiveArithmetic.Equivalent
    (CarriedArithmetic.stateEquiv s hs
      (eval (ProjectiveArithmetic.coordinates x y) ProjectiveReciprocal.divisionConstruction))
    (stateDivision s hs (CarriedArithmetic.stateEquiv s hs (ProjectiveArithmetic.numberPoint x))
      (CarriedArithmetic.stateEquiv s hs (ProjectiveArithmetic.numberPoint y))) at raw
  have normed := ProjectiveArithmetic.equivalent_trans
    (map_equivalent (CarriedArithmetic.stateEquiv s hs)
      (IncidenceReciprocalCoordinates.division_normalized_of_formula x y hy h)) raw
  rw [IncidenceReciprocalCoordinates.division_of_formula x y h] at raw
  exact ⟨hc.1, raw, state_finite_of_equivalent s hs normed, normed⟩

/-- All six actual operations share the same frame; division's exact finite
input guard stays visible rather than excluding zero-valued packet registers. -/
def CarriedCoordinates (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x y : ℂ) : Prop :=
  SignedIncidenceSolution.CarriedCoordinates s hs x y ∧
    ReciprocalCoordinates s hs x ∧ (y ≠ 0 → DivisionCoordinates s hs x y)

theorem carried_coordinates_of_formulas
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x y : ℂ)
    (hfour : CubicCheckerCore.Holds SignedIncidenceSolution.jointCoreFormula)
    (hr : CubicCheckerCore.Holds IncidenceReciprocalCore.reciprocalFormula)
    (hd : CubicCheckerCore.Holds IncidenceReciprocalCore.divisionFormula) :
    CarriedCoordinates s hs x y :=
  ⟨SignedIncidenceSolution.carried_coordinates_of_formulas s hs x y
      hfour.1.1 hfour.1.2 hfour.2.1 hfour.2.2,
    carried_reciprocal_of_formula s hs x hr, fun hy => carried_division_of_formula s hs x y hy hd⟩

theorem carried_coordinates_of_accepted
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (code : Nat) (h : checkTraceProofCode code (encodeNFormula jointFormula) = true) (x y : ℂ) :
    CarriedCoordinates s hs x y := by
  obtain ⟨hfour, hr, hd⟩ := joint_formulas_of_accepted code h
  exact carried_coordinates_of_formulas s hs x y hfour hr hd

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

/-- Exact orbit, actual stored sections and readouts, and all six coordinate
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

/-- One constructed six-claim member follows the original complete history,
with no extra source admission or certificate truth premise. -/
theorem solution_member_history (compact : Bool) (ρ : Nat → Nat) :
    ∃ (source : (datum compact).State) (h : ProofMember source ρ jointCode jointFormula),
      Geometry.History (traceCertificatePacket source ρ jointCode jointFormula)
        ((fun n => (executionDatum compact).orbit n (traceCertificatePacket source ρ jointCode jointFormula)),
          fun _ => (Geometry.solution (Nat ⊕ Nat)).val.1 compact) ∧
      ∀ n i j, HistoryCoordinates h n i j := by
  obtain ⟨source, h⟩ := solution_member compact ρ
  exact ⟨source, h, MemberGeometry.packet_history h, fun n i j => coordinates_in_history h n i j⟩

end Concise.FieldIncidenceSolution
