import Drk.Papers.NoFreeParameters.ActualRelativeScalarReadout
import Drk.Papers.NoFreeParameters.KernelBoundaryResponse

/-!
Connect the kernel-derived horizontal response to the actual produced marker
and actual relative phase return of the implemented CH2/CP2 family. The
admitted carrier is defined by horizontal vanishing at the produced anchor,
independently of the entering line. The literal marker jet has exactly this
nullspace; the calculated carried pair then proves that it is the complex
line through the entering anchor. This supplies C7 for that horizontal
response, with no carrier equality or channel-containment input.

The relative comparison is read from actual successor states. Its action and
derivative on the entire horizontal carrier are exp(-it) and -i. This is the
relative phase return, not the one-step quarter matrix which interchanges the
horizontal and normal lines. The horizontal carrier is not the normal plane,
primitive vertical line, or all whole-state variations. These are identities
of the implemented family on either sign, not universal realization selection.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualHorizontalResponse

open Matrix KernelJetCarrier GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedBoundaryResponse ActualBoundaryScalarReadout ActualBoundaryJetDescent
open ActualRelativePhaseGenerator

variable {compact : Bool} {Index : Type*} {s : State compact Index}

private theorem overlap_add_left (v w q : Vec) :
    overlap (v + w) q = overlap v q + overlap w q := by
  simp [overlap, add_mul, Finset.sum_add_distrib]

private theorem overlap_smul_left (c : ℂ) (v q : Vec) :
    overlap (c • v) q = c * overlap v q := by
  simp only [overlap, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private theorem overlap_unit {u : Vec} (hu : ∑ i, Complex.normSq (u i) = 1) :
    overlap u u = 1 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) hu
  simpa [overlap, Complex.normSq_eq_conj_mul_self, mul_comm] using h

/-- The boundary carrier is defined by its horizontal condition, before any
identification with a generated line. -/
-- Review role: SUPPORT | ActualHorizontalResponse.horizontalCarrier
def horizontalCarrier (s : State compact Index) : Submodule ℂ Vec where
  carrier := {v | Horizontal (producedAnchor s) v}
  zero_mem' := by simp [Horizontal, overlap]
  add_mem' := by
    intro v w hv hw
    change overlap (v + w) (producedAnchor s) = 0
    rw [overlap_add_left, hv, hw, add_zero]
  smul_mem' := by
    intro c v hv
    change overlap (c • v) (producedAnchor s) = 0
    rw [overlap_smul_left, hv, mul_zero]

/-- The carrier is exactly the nullspace of the literal successor marker's
spatial differential, with its original nonzero kernel scale retained. -/
-- Review role: MAIN | ActualHorizontalResponse.mem_horizontalCarrier_iff_actualJet_zero
theorem mem_horizontalCarrier_iff_actualJet_zero (hs : GluedAdmitted compact Index s)
    (v : Vec) : v ∈ horizontalCarrier s ↔ actualJet s v = 0 :=
  (actualJet_zero_iff_horizontal hs v).symm

/-- Only the normed coordinate presentation changes; no inner-product
instance is assigned to the sup-normed function carrier. -/
-- Review role: SUPPORT | ActualHorizontalResponse.euclideanCoordinates
def euclideanCoordinates : Vec ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm.toLinearEquiv

/-- The same carrier is the canonical kernel-horizontal space already used
by KernelBoundaryResponse, at the actual produced basepoint. -/
-- Review role: BRIDGE | ActualHorizontalResponse.horizontalCarrier_eq_kernel_horizontal
theorem horizontalCarrier_eq_kernel_horizontal (s : State compact Index) :
    (horizontalCarrier s).map euclideanCoordinates.toLinearMap =
      KernelBoundaryResponse.horizontal (euclideanCoordinates (producedAnchor s)) := by
  have hmem (v : Vec) : v ∈ horizontalCarrier s ↔
      euclideanCoordinates v ∈
        KernelBoundaryResponse.horizontal (euclideanCoordinates (producedAnchor s)) := by
    rfl
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hmem w).mp hw
  · intro hv
    refine ⟨euclideanCoordinates.symm v, ?_, euclideanCoordinates.apply_symm_apply v⟩
    exact (hmem _).mpr (by simpa using hv)

/-- The pair spans by its calculated nonzero quadratic; horizontal vanishing
then removes the companion coefficient. The line equality is a conclusion. -/
-- Review role: MAIN | ActualHorizontalResponse.horizontalCarrier_eq_entering_line
theorem horizontalCarrier_eq_entering_line (hs : GluedAdmitted compact Index s) :
    horizontalCarrier s = Submodule.span ℂ {s.direction} := by
  let c := CarriedAnchorFrame.companion s.phase s.direction
  have hq : producedAnchor s = -c := own_direction hs.2.2
  have hc : overlap c c = 1 :=
    overlap_unit (CarriedAnchorFrame.companion_normSq hs.2.1 hs.2.2)
  have hspan : Submodule.span ℂ {s.direction, c} = ⊤ := by
    have hp := CommutatorSelection.pair_span_eq_top s.direction c (-1) (by norm_num)
      (by simpa using CarriedAnchorFrame.pairBlock_square hs.2.1 hs.2.2)
    simpa only [Matrix.range_cons_cons_empty] using hp
  have hqpair : overlap c (producedAnchor s) = -1 := by
    rw [hq]
    simpa [overlap] using congrArg Neg.neg hc
  apply le_antisymm
  · intro v hv
    have hm : v ∈ Submodule.span ℂ {s.direction, c} := by rw [hspan]; trivial
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hm
    change overlap (a • s.direction + b • c) (producedAnchor s) = 0 at hv
    rw [overlap_add_left, overlap_smul_left, overlap_smul_left,
      actual_input_horizontal hs, hqpair] at hv
    have hb : b = 0 := by simpa using hv
    rw [hb, zero_smul, add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
  · apply Submodule.span_le.mpr
    rintro v (rfl : v = s.direction)
    exact actual_input_horizontal hs

/-- A literal marker has no additional zero-direction outside the entering
complex line. This concerns its nullspace, not its scalar image. -/
-- Review role: MAIN | ActualHorizontalResponse.actualJet_zero_iff_entering_line
theorem actualJet_zero_iff_entering_line (hs : GluedAdmitted compact Index s) (v : Vec) :
    actualJet s v = 0 ↔ v ∈ Submodule.span ℂ {s.direction} := by
  rw [← mem_horizontalCarrier_iff_actualJet_zero hs, horizontalCarrier_eq_entering_line hs]

/-- Actual kernel-horizontal admission and the entering generated absorber
are specified independently; their inclusion uses actual orthogonality. -/
-- Review role: SUPPORT | ActualHorizontalResponse.boundaryResponse
def boundaryResponse (hs : GluedAdmitted compact Index s) : Exhaustion.ResponseData Vec where
  admitted := horizontalCarrier s
  absorber := Submodule.span ℂ {s.direction}
  absorber_le := by
    apply Submodule.span_le.mpr
    rintro v (rfl : v = s.direction)
    exact actual_input_horizontal hs

/-- C7 is calculated for the actual kernel-derived horizontal response. -/
-- Review role: MAIN | ActualHorizontalResponse.boundaryResponse_c7
theorem boundaryResponse_c7 (hs : GluedAdmitted compact Index s) :
    (boundaryResponse hs).C7 := horizontalCarrier_eq_entering_line hs

/-- Single-channel behavior follows from the calculated carrier equality;
it is not an assumption used to establish that equality. -/
-- Review role: BRIDGE | ActualHorizontalResponse.horizontalCarrier_singleChannel
theorem horizontalCarrier_singleChannel (hs : GluedAdmitted compact Index s) :
    Exhaustion.SingleChannel (horizontalCarrier s) := by
  rw [horizontalCarrier_eq_entering_line hs]
  intro x hx y hy hlin
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hx0 : a • s.direction ≠ 0 := by simpa using hlin.ne_zero 0
  have ha : a ≠ 0 := by intro h; exact hx0 (by simp [h])
  exact ((LinearIndependent.pair_iff' hx0).mp hlin) (b / a)
    (by rw [smul_smul, div_mul_cancel₀ _ ha])

/-- The entire actual horizontal carrier has the entering phase weight. -/
-- Review role: MAIN | ActualHorizontalResponse.comparison_on_horizontal
theorem comparison_on_horizontal (hs : GluedAdmitted compact Index s)
    {v : Vec} (hv : v ∈ horizontalCarrier s) (t : ℝ) :
    (comparison s t).mulVec v = Complex.exp (-((t : ℂ) * Complex.I)) • v := by
  rw [horizontalCarrier_eq_entering_line hs] at hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [Matrix.mulVec_smul, comparison_on_input hs]
  simp only [smul_smul]
  rw [mul_comm]

/-- Stability follows from the calculated actual comparison action. -/
-- Review role: BRIDGE | ActualHorizontalResponse.comparison_preserves_horizontal
theorem comparison_preserves_horizontal (hs : GluedAdmitted compact Index s)
    {v : Vec} (hv : v ∈ horizontalCarrier s) (t : ℝ) :
    (comparison s t).mulVec v ∈ horizontalCarrier s := by
  rw [comparison_on_horizontal hs hv]
  exact (horizontalCarrier s).smul_mem _ hv

/-- The same actual comparison supplies channel containment, with no such
containment premise in the response construction or the C7 theorem. -/
-- Review role: BRIDGE | ActualHorizontalResponse.comparison_mem_absorber
theorem comparison_mem_absorber (hs : GluedAdmitted compact Index s)
    {v : Vec} (hv : v ∈ (boundaryResponse hs).admitted) (t : ℝ) :
    (comparison s t).mulVec v ∈ (boundaryResponse hs).absorber := by
  rw [← boundaryResponse_c7 hs]
  exact comparison_preserves_horizontal hs hv t

/-- The full evaluated image of the actual relative comparison equals the
independently specified absorber. Its reverse inclusion uses the calculated
inverse phase, not a surjectivity or channel premise. -/
-- Review role: MAIN | ActualHorizontalResponse.comparison_image_eq_absorber
theorem comparison_image_eq_absorber (hs : GluedAdmitted compact Index s) (t : ℝ) :
    (horizontalCarrier s).map (comparison s t).mulVecLin =
      (boundaryResponse hs).absorber := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact comparison_mem_absorber hs hv t
  · intro v hv
    have hvH := (boundaryResponse hs).absorber_le hv
    have hw := (horizontalCarrier s).smul_mem (Complex.exp ((t : ℂ) * Complex.I)) hvH
    refine ⟨Complex.exp ((t : ℂ) * Complex.I) • v, hw, ?_⟩
    change (comparison s t).mulVec (Complex.exp ((t : ℂ) * Complex.I) • v) = v
    rw [comparison_on_horizontal hs hw, smul_smul, ← Complex.exp_add]
    simp

/-- Differentiate the actual return comparison on every horizontal vector,
extending the existing calculated input derivative by complex linearity. -/
-- Review role: MAIN | ActualHorizontalResponse.comparison_horizontal_derivative
theorem comparison_horizontal_derivative (hs : GluedAdmitted compact Index s)
    {v : Vec} (hv : v ∈ horizontalCarrier s) :
    HasDerivAt (fun t : ℝ => (comparison s t).mulVec v) (-Complex.I • v) 0 := by
  rw [horizontalCarrier_eq_entering_line hs] at hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h := HasDerivAt.const_smul c (comparison_input_derivative hs)
  change HasDerivAt (fun t : ℝ => c • (comparison s t).mulVec s.direction)
    (c • (-Complex.I • s.direction)) 0 at h
  simpa only [← Matrix.mulVec_smul, smul_comm c (-Complex.I)] using h

/-- The calculated derivative remains in the same actual horizontal carrier. -/
-- Review role: BRIDGE | ActualHorizontalResponse.comparison_derivative_preserves_horizontal
theorem comparison_derivative_preserves_horizontal (hs : GluedAdmitted compact Index s)
    {v : Vec} (hv : v ∈ horizontalCarrier s) :
    deriv (fun t : ℝ => (comparison s t).mulVec v) 0 ∈ horizontalCarrier s := by
  rw [(comparison_horizontal_derivative hs hv).deriv]
  exact (horizontalCarrier s).smul_mem _ hv

/-- The same actual input and actual comparison velocity generate the
entire real horizontal carrier. This identifies the real return orbit without
assuming equality of a generated complex action and the ambient one. -/
-- Review role: MAIN | ActualHorizontalResponse.horizontalCarrier_eq_real_velocity_span
theorem horizontalCarrier_eq_real_velocity_span (hs : GluedAdmitted compact Index s) :
    (horizontalCarrier s).restrictScalars ℝ =
      Submodule.span ℝ {s.direction,
        deriv (fun t : ℝ => (comparison s t).mulVec s.direction) 0} := by
  rw [(comparison_input_derivative hs).deriv]
  ext v
  change v ∈ horizontalCarrier s ↔
    v ∈ Submodule.span ℝ {s.direction, -Complex.I • s.direction}
  rw [horizontalCarrier_eq_entering_line hs, Submodule.mem_span_singleton,
    Submodule.mem_span_pair]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z.re, -z.im, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_neg]
    calc
      _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * s.direction i := by ring
      _ = _ := by rw [Complex.re_add_im]
  · rintro ⟨a, b, rfl⟩
    refine ⟨(a : ℂ) - (b : ℂ) * Complex.I, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring

/-- Renewed actual admission supplies C7 and the complete horizontal
derivative law at every event, retaining arbitrary indexed section content. -/
-- Review role: MAIN | ActualHorizontalResponse.recursive_horizontal_response
theorem recursive_horizontal_response (hs : GluedAdmitted compact Index s) (n : ℕ) :
    let x := ((gluedProposal compact Index).successor^[n]) s
    ∃ hx : GluedAdmitted compact Index x, (boundaryResponse hx).C7 ∧
      ∀ v ∈ horizontalCarrier x,
        HasDerivAt (fun t : ℝ => (comparison x t).mulVec v) (-Complex.I • v) 0 := by
  have hx := DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index) hs n
  exact ⟨hx, boundaryResponse_c7 hx, fun _ hv => comparison_horizontal_derivative hx hv⟩

end Drk.FPL.ActualHorizontalResponse
