import Drk.Papers.NoFreeParameters.ActualPhaseResponseLine
import Drk.Papers.NoFreeParameters.ActualInputIsotropy
import Drk.Papers.NoFreeParameters.BoundaryLeviLayer

/-!
Locate the already calculated phase response at its PRODUCED anchor.  It is
horizontal at the input anchor, but is exactly i*q at the output anchor q.
Thus its real line is the vertical Hopf line at q, and its contact coordinate
is one.  The pairing defining this coordinate is decoded from the same signed
kernel's first jet; no new kernel normalization or new action is introduced.

The elementary tangent/horizontal splitting is stated in arbitrary complex
coordinate dimension.  Its application to the actual successor is the existing
C2 construction.  For the noncompact ball the unit sphere is its boundary;
for the compact branch this is the unit tangent-direction sphere, NOT an ideal
boundary of CP2. The entering anchor supplies a unit horizontal witness whose
calculated Levi bracket generates exactly the actual response line. This is
the constructed complex model's primitive second layer, not yet a field-neutral
identification or the quaternionic/octonionic full-input isotropy suppliers.
-/

noncomputable section
namespace Drk.FPL.ProducedBoundaryResponse

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

open KernelJetCarrier GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ActualPhaseResponseLine

variable {n : Type*} [Fintype n]

/-- Real tangent condition on the unit sphere, written in the maintained pairing. -/
-- Review role: SUPPORT | ProducedBoundaryResponse.SphereTangent
def SphereTangent (q v : n → ℂ) : Prop := (overlap v q).re = 0

/-- The complex horizontal distribution at the same point. -/
-- Review role: SUPPORT | ProducedBoundaryResponse.Horizontal
def Horizontal (q v : n → ℂ) : Prop := overlap v q = 0

/-- The real contact coordinate. Its kernel on the sphere tangent is horizontal. -/
-- Review role: SUPPORT | ProducedBoundaryResponse.contact
def contact (q v : n → ℂ) : ℝ := (overlap v q).im

/-- Vertical phase rotations at the produced point, with a real span. -/
-- Review role: SUPPORT | ProducedBoundaryResponse.verticalLine
def verticalLine (q : n → ℂ) : Submodule ℝ (n → ℂ) :=
  Submodule.span ℝ {Complex.I • q}

private theorem overlap_smul_left (c : ℂ) (v q : n → ℂ) :
    overlap (c • v) q = c * overlap v q := by
  simp [overlap, Finset.mul_sum, mul_assoc]

private theorem overlap_sub_left (v w q : n → ℂ) :
    overlap (v - w) q = overlap v q - overlap w q := by
  simp [overlap, sub_mul, Finset.sum_sub_distrib]

private theorem overlap_unit {q : n → ℂ}
    (hq : ∑ i, Complex.normSq (q i) = 1) : overlap q q = 1 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) hq
  simpa [overlap, Complex.normSq_eq_conj_mul_self, mul_comm] using h

/-- The scalar coordinate comes from the actual first kernel jet at weight p. -/
-- Review role: BRIDGE | ProducedBoundaryResponse.jet_contact
theorem jet_contact (p : ℕ) (q v : n → ℂ) :
    (jet p q v).im = (p : ℝ) * contact q v := by
  simp [jet, contact, Complex.mul_im]

/-- Use a regular kernel jet at the zero label; never evaluate a singular
diagonal kernel at a unit boundary label. -/
-- Review role: BRIDGE | ProducedBoundaryResponse.contact_from_kernel_derivative
theorem contact_from_kernel_derivative (compact : Bool) (p : ℕ) (q v : n → ℂ) :
    HasDerivAt (fun t : ℝ => kernel compact p v (t • q)) (jet p q v) 0 ∧
      (jet p q v).im = (p : ℝ) * contact q v :=
  ⟨kernel_first_derivative compact p v q, jet_contact p q v⟩

/-- The normalized vertical velocity has contact value one. -/
-- Review role: BRIDGE | ProducedBoundaryResponse.vertical_contact
theorem vertical_contact {q : n → ℂ}
    (hq : ∑ i, Complex.normSq (q i) = 1) :
    contact q (Complex.I • q) = 1 ∧ SphereTangent q (Complex.I • q) := by
  simp [contact, SphereTangent, overlap_smul_left, overlap_unit hq]

/-- On the real tangent space, zero contact coordinate is exactly horizontality. -/
-- Review role: BRIDGE | ProducedBoundaryResponse.contact_zero_iff_horizontal
theorem contact_zero_iff_horizontal {q v : n → ℂ} (hv : SphereTangent q v) :
    contact q v = 0 ↔ Horizontal q v := by
  unfold contact Horizontal
  constructor
  · intro hi
    exact Complex.ext (by simpa using hv) (by simpa using hi)
  · intro h
    simp [h]

/-- Every tangent velocity has a calculated horizontal/vertical decomposition.
This identifies the one-dimensional quotient in the complex sphere model. -/
-- Review role: BRIDGE | ProducedBoundaryResponse.tangent_decomposition
theorem tangent_decomposition {q v : n → ℂ}
    (hq : ∑ i, Complex.normSq (q i) = 1) (hv : SphereTangent q v) :
    Horizontal q (v - (contact q v : ℂ) • (Complex.I • q)) ∧
      v = (v - (contact q v : ℂ) • (Complex.I • q)) +
        (contact q v : ℂ) • (Complex.I • q) := by
  refine ⟨?_, (sub_add_cancel _ _).symm⟩
  unfold Horizontal
  rw [overlap_sub_left, overlap_smul_left, overlap_smul_left, overlap_unit hq]
  apply Complex.ext <;> simp [contact, Complex.mul_re, Complex.mul_im, SphereTangent] at *
  exact hv

section Actual

variable {compact : Bool} {Index : Type*}

/-- The produced unit direction is read from the same actual successor.
It is a boundary point for the noncompact ball. -/
-- Review role: SUPPORT | ProducedBoundaryResponse.producedAnchor
def producedAnchor (s : State compact Index) : Vec :=
  ((gluedProposal compact Index).successor s).direction

private theorem producedAnchor_formula {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    producedAnchor s = -CarriedAnchorFrame.companion s.phase s.direction :=
  own_direction hs.2.2

private theorem producedAnchor_unit {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    ∑ i, Complex.normSq (producedAnchor s i) = 1 :=
  (glued_step_admitted compact Index hs).2.2

/-- The entering anchor supplies an actual unit horizontal direction at q.
It will witness the nonzero Levi bracket without an independent choice. -/
-- Review role: BRIDGE | ProducedBoundaryResponse.actual_input_horizontal
theorem actual_input_horizontal {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    Horizontal (producedAnchor s) s.direction := by
  rw [producedAnchor_formula hs]
  simp [Horizontal, overlap, CarriedAnchorFrame.companion, Fin.sum_univ_two]
  ring

/-- The same response previously transverse to u is vertical at its output q. -/
-- Review role: MAIN | ProducedBoundaryResponse.actual_response_is_vertical
theorem actual_response_is_vertical {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    responseVector s = Complex.I • producedAnchor s := by
  rw [producedAnchor_formula hs]
  simp [responseVector]

/-- This is an identity of actual admitted-curve derivatives, not merely vectors. -/
-- Review role: BRIDGE | ProducedBoundaryResponse.actual_vertical_derivative
theorem actual_vertical_derivative {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt (fun t : ℝ => ((gluedProposal compact Index).successor
      (phaseCurve compact Index s t)).direction) (Complex.I • producedAnchor s) 0 := by
  rw [← actual_response_is_vertical hs]
  exact response_hasDerivAt hs

/-- The actual response has nonzero vertical quotient coordinate at the output. -/
-- Review role: MAIN | ProducedBoundaryResponse.actual_contact_response
theorem actual_contact_response {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    contact (producedAnchor s) (responseVector s) = 1 ∧
      SphereTangent (producedAnchor s) (responseVector s) := by
  rw [actual_response_is_vertical hs]
  exact vertical_contact (producedAnchor_unit hs)

/-- The existing real response line is the vertical line at the produced point. -/
-- Review role: MAIN | ProducedBoundaryResponse.actual_line_eq_vertical
theorem actual_line_eq_vertical {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    responseLine s = verticalLine (producedAnchor s) := by
  unfold responseLine verticalLine
  rw [actual_response_is_vertical hs]

/-- In this construction the line readout descends to the produced point,
independently of additional carried content. This is not a field-neutral descent. -/
-- Review role: BRIDGE | ProducedBoundaryResponse.actual_line_eq_of_same_output_anchor
theorem actual_line_eq_of_same_output_anchor {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (hq : producedAnchor s = producedAnchor t) : responseLine s = responseLine t := by
  rw [actual_line_eq_vertical hs, actual_line_eq_vertical ht, hq]

/-- Differentiate the maintained-pairing horizontal fields at the actual
produced point. The entering anchor itself supplies the horizontal witness. -/
-- Review role: MAIN | ProducedBoundaryResponse.actual_levi_bracket
theorem actual_levi_bracket {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    BoundaryLeviLayer.leviBracket (producedAnchor s) s.direction
      (Complex.I • s.direction) = (-2 : ℝ) • responseVector s := by
  rw [actual_response_is_vertical hs]
  exact BoundaryLeviLayer.leviBracket_unit_horizontal _ _
    (actual_input_horizontal hs) hs.2.2

/-- The actual phase response spans precisely the calculated Levi-generated
layer, rather than an independently supplied vertical coordinate. -/
-- Review role: MAIN | ProducedBoundaryResponse.actual_line_eq_levi_layer
theorem actual_line_eq_levi_layer {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    responseLine s = BoundaryLeviLayer.generatedLayer (producedAnchor s) := by
  rw [actual_line_eq_vertical hs,
    BoundaryLeviLayer.generatedLayer_eq_verticalLine _ _
      (actual_input_horizontal hs) hs.2.2]
  rfl

/-- Transport every carried input field and the calculated primitive layer
with the same unitary. This uses the existing actual-successor covariance. -/
-- Review role: BRIDGE | ProducedBoundaryResponse.actual_levi_layer_covariant
theorem actual_levi_layer_covariant (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {v : Vec}
    (hv : v ∈ BoundaryLeviLayer.generatedLayer (producedAnchor s)) :
    U.mulVec v ∈ BoundaryLeviLayer.generatedLayer
      (producedAnchor (ActualSuccessorCovariance.transportState compact Index U s)) := by
  rw [← actual_line_eq_levi_layer hs] at hv
  rw [← actual_line_eq_levi_layer
    (ActualSuccessorCovariance.transportState_admitted compact Index U hU hs)]
  exact responseLine_covariant U hU hs hv

/-- Within the implemented unitary action, the full input stabilizer and
its action on the same primitive layer are both explicitly the identity. -/
-- Review role: MAIN | ProducedBoundaryResponse.actual_full_input_isotropy
theorem actual_full_input_isotropy (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    (hfix : ActualSuccessorCovariance.transportState compact Index U s = s) :
    U = 1 ∧ ∀ v ∈ BoundaryLeviLayer.generatedLayer (producedAnchor s),
      U.mulVec v = v := by
  have h := ActualInputIsotropy.eq_one_of_transportState_fixed U hU hs.2 hfix
  refine ⟨h, ?_⟩
  simp [h]

/-- The identification applies to every renewed state in the same history. -/
-- Review role: BRIDGE | ProducedBoundaryResponse.actual_recursive_line_eq_levi_layer
theorem actual_recursive_line_eq_levi_layer {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (m : ℕ) :
    responseLine (((gluedProposal compact Index).successor^[m]) s) =
      BoundaryLeviLayer.generatedLayer
        (producedAnchor (((gluedProposal compact Index).successor^[m]) s)) :=
  actual_line_eq_levi_layer
    (DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs m)

/-- A genuine interior probe of the produced phase velocity. -/
-- Review role: SUPPORT | ProducedBoundaryResponse.interiorProbe
def interiorProbe (s : State compact Index) : Vec :=
  (1 / 2 : ℂ) • responseVector s

-- Review role: BRIDGE | ProducedBoundaryResponse.interiorProbe_normSq
theorem interiorProbe_normSq {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    ∑ i, Complex.normSq (interiorProbe s i) = 1 / 4 := by
  have hq := producedAnchor_unit hs
  simp only [interiorProbe, actual_response_is_vertical hs,
    Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_I, one_mul]
  norm_num [map_div₀]
  simp only [Fin.sum_univ_two] at hq
  nlinarith

/-- Both signed maintained kernels detect the same nonzero actual phase velocity
through their degree-three first jet.  The evaluation point has norm 1/2 and
the labels t*q are interior whenever |t|<1; no boundary evaluation functional
or value of the singular diagonal kernel is used. -/
-- Review role: MAIN | ProducedBoundaryResponse.actual_kernel_jet_response
theorem actual_kernel_jet_response {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt (fun t : ℝ => kernel compact 3 (interiorProbe s)
      (t • producedAnchor s)) (jet 3 (producedAnchor s) (interiorProbe s)) 0 ∧
      (jet 3 (producedAnchor s) (interiorProbe s)).im = 3 / 2 := by
  refine ⟨kernel_first_derivative compact 3 _ _, ?_⟩
  have h := (actual_contact_response hs).1
  rw [jet_contact]
  simp only [contact, interiorProbe, overlap_smul_left] at *
  norm_num [Complex.mul_im, h]

end Actual
end Drk.FPL.ProducedBoundaryResponse
