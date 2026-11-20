import Drk.Papers.NoFreeParameters.ActualBoundaryScalarReadout
import Drk.Papers.NoFreeParameters.ActualGeneratorSector

/-!
The actual produced anchor q and its phase response i*q span a real plane.
This plane is precisely the metric normal space to the horizontal kernel at
q. It therefore descends to that horizontal boundary data, and every real
metric isometry preserving the data preserves the same plane. Complex
linearity and fixedness of the complete input are not hypotheses of this
preservation result.

The identification is calculated for the existing CH2/CP2 construction. The
normal plane has two real directions (radial and phase); it is not the single
primitive Hopf response line. For CP2 the boundary data here belongs to the
unit tangent-direction sphere. No field-neutral identification with the
quaternionic or octonionic horizontal distribution is asserted.
-/

noncomputable section
namespace Drk.FPL.ActualBoundaryPhasePlane

open KernelJetCarrier GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedBoundaryResponse ActualPhaseResponseLine ActualGeneratorSector
open ActualBoundaryScalarReadout
open ActualSuccessorCovariance

/-- The real plane containing the radial direction and its phase rotation. -/
-- Review role: SUPPORT | ActualBoundaryPhasePlane.phasePlane
def phasePlane (q : Vec) : Submodule ℝ Vec :=
  Submodule.span ℝ {q, Complex.I • q}

private theorem overlap_smul_left (c : ℂ) (v q : Vec) :
    overlap (c • v) q = c * overlap v q := by
  simp only [overlap, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  ring

private theorem overlap_sub_left (v w q : Vec) :
    overlap (v - w) q = overlap v q - overlap w q := by
  simp [overlap, sub_mul, Finset.sum_sub_distrib]

private theorem overlap_swap (v w : Vec) : overlap v w = star (overlap w v) := by
  simp [overlap, mul_comm]

private theorem realPairing_self_eq (v : Vec) :
    realPairing v v = Complex.normSq (v 0) + Complex.normSq (v 1) := by
  simp [realPairing, overlap, Fin.sum_univ_two, Complex.normSq_apply,
    Complex.mul_re]

private theorem eq_zero_of_realPairing_self_zero {v : Vec}
    (hv : realPairing v v = 0) : v = 0 := by
  rw [realPairing_self_eq] at hv
  have h0 := Complex.normSq_nonneg (v 0)
  have h1 := Complex.normSq_nonneg (v 1)
  have hz0 : Complex.normSq (v 0) = 0 := by linarith
  have hz1 : Complex.normSq (v 1) = 0 := by linarith
  have v0 : v 0 = 0 := Complex.normSq_eq_zero.mp hz0
  have v1 : v 1 = 0 := Complex.normSq_eq_zero.mp hz1
  funext i
  fin_cases i <;> assumption

/-- The real radial/phase plane is exactly the complex line through q. -/
-- Review role: BRIDGE | ActualBoundaryPhasePlane.mem_phasePlane_iff_complex_multiple
theorem mem_phasePlane_iff_complex_multiple {q v : Vec} :
    v ∈ phasePlane q ↔ ∃ z : ℂ, z • q = v := by
  rw [phasePlane, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨(a : ℂ) + (b : ℂ) * Complex.I, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  · rintro ⟨z, rfl⟩
    refine ⟨z.re, z.im, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ← add_mul, Complex.re_add_im]

/-- A nonzero change of complex representative leaves the real phase plane
unchanged, including arbitrary unit determinant phases. -/
-- Review role: BRIDGE | ActualBoundaryPhasePlane.phasePlane_smul_eq
theorem phasePlane_smul_eq (q : Vec) {c : ℂ} (hc : c ≠ 0) :
    phasePlane (c • q) = phasePlane q := by
  ext v
  rw [mem_phasePlane_iff_complex_multiple, mem_phasePlane_iff_complex_multiple]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z * c, by simpa only [smul_smul] using hz⟩
  · rintro ⟨z, hz⟩
    refine ⟨z / c, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hc]
    exact hz

/-- The phase plane can be recovered from the horizontal subspace and real
metric alone. -/
-- Review role: MAIN | ActualBoundaryPhasePlane.mem_phasePlane_iff_normal
theorem mem_phasePlane_iff_normal {q v : Vec}
    (hq : ∑ i, Complex.normSq (q i) = 1) :
    v ∈ phasePlane q ↔ ∀ w, Horizontal q w → realPairing v w = 0 := by
  rw [mem_phasePlane_iff_complex_multiple]
  constructor
  · rintro ⟨z, rfl⟩ w hw
    unfold realPairing
    rw [overlap_smul_left, overlap_swap q w, hw, star_zero, mul_zero]
    rfl
  · intro hv
    let h : Vec := v - overlap v q • q
    have hh : Horizontal q h := BoundaryLeviLayer.horizontalField_horizontal v q hq
    have hqh : overlap q h = 0 := by rw [overlap_swap, hh, star_zero]
    have hself : realPairing h h = 0 := by
      change (overlap (v - overlap v q • q) h).re = 0
      rw [overlap_sub_left, overlap_smul_left, hqh, mul_zero, sub_zero]
      exact hv h hh
    have hz := eq_zero_of_realPairing_self_zero hself
    refine ⟨overlap v q, ?_⟩
    exact (sub_eq_zero.mp hz).symm

/-- Equal horizontal boundary data determine equal real phase planes. -/
-- Review role: MAIN | ActualBoundaryPhasePlane.phasePlane_eq_of_horizontal_eq
theorem phasePlane_eq_of_horizontal_eq {q p : Vec}
    (hq : ∑ i, Complex.normSq (q i) = 1)
    (hp : ∑ i, Complex.normSq (p i) = 1)
    (hh : ∀ v, Horizontal q v ↔ Horizontal p v) :
    phasePlane q = phasePlane p := by
  ext v
  simp only [mem_phasePlane_iff_normal hq, mem_phasePlane_iff_normal hp, hh]

/-- A real metric isometry transports the plane whenever it transports the
horizontal boundary data. No complex-linearity premise is used. -/
-- Review role: MAIN | ActualBoundaryPhasePlane.phasePlane_transport
theorem phasePlane_transport {q p v : Vec}
    (hq : ∑ i, Complex.normSq (q i) = 1)
    (hp : ∑ i, Complex.normSq (p i) = 1)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hh : ∀ x, Horizontal q x ↔ Horizontal p (U x)) :
    v ∈ phasePlane q ↔ U v ∈ phasePlane p := by
  rw [mem_phasePlane_iff_normal hq, mem_phasePlane_iff_normal hp]
  constructor
  · intro hv w hw
    obtain ⟨x, rfl⟩ := U.surjective w
    rw [hmetric]
    exact hv x ((hh x).mpr hw)
  · intro hv x hx
    rw [← hmetric]
    exact hv (U x) ((hh x).mp hx)

variable {compact : Bool} {Index : Type*}

/-- The two directions are supplied by the same actual successor and its
calculated phase derivative. -/
-- Review role: SUPPORT | ActualBoundaryPhasePlane.actualPlane
def actualPlane (s : State compact Index) : Submodule ℝ Vec :=
  Submodule.span ℝ {producedAnchor s, responseVector s}

/-- Identify the actual plane without adding an independent phase direction. -/
-- Review role: BRIDGE | ActualBoundaryPhasePlane.actualPlane_eq_phasePlane
theorem actualPlane_eq_phasePlane {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    actualPlane s = phasePlane (producedAnchor s) := by
  rw [actualPlane, actual_response_is_vertical hs]
  rfl

/-- The actual companion calculation changes only the complex representative
of the plane when the stored determinant phase changes. -/
-- Review role: BRIDGE | ActualBoundaryPhasePlane.actualPlane_eq_input_companion_plane
theorem actualPlane_eq_input_companion_plane {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    actualPlane s = phasePlane (CarriedAnchorFrame.companion 1 s.direction) := by
  have hphase : s.phase ≠ 0 := by
    intro hz
    have h := hs.2.1
    rw [hz, norm_zero] at h
    norm_num at h
  have hq : producedAnchor s = -s.phase • CarriedAnchorFrame.companion 1 s.direction := by
    change (sharedReturn s.phase s.direction).mulVec s.direction = _
    rw [own_direction hs.2.2]
    funext i
    fin_cases i <;> simp [CarriedAnchorFrame.companion]
  rw [actualPlane_eq_phasePlane hs, hq]
  exact phasePlane_smul_eq _ (neg_ne_zero.mpr hphase)

/-- The same entering anchor determines the same actual plane even for
different carried determinant phases and additional section content. -/
-- Review role: MAIN | ActualBoundaryPhasePlane.actualPlane_descends_input_anchor
theorem actualPlane_descends_input_anchor {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (hu : s.direction = t.direction) : actualPlane s = actualPlane t := by
  rw [actualPlane_eq_input_companion_plane hs, actualPlane_eq_input_companion_plane ht, hu]

/-- The actual nonzero phase variation stays in one fixed real plane along
the entire admitted phase curve. This is independent of the embedded algebra
generated by the discrete return matrix. -/
-- Review role: MAIN | ActualBoundaryPhasePlane.actualPlane_phaseCurve
theorem actualPlane_phaseCurve {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    actualPlane (phaseCurve compact Index s t) = actualPlane s :=
  actualPlane_descends_input_anchor (phase_curve_admitted compact Index hs t) hs rfl

/-- The same whole-input transport moves both generators of the actual plane. -/
-- Review role: BRIDGE | ActualBoundaryPhasePlane.actualPlane_transport_mem
theorem actualPlane_transport_mem (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {v : Vec} (hv : v ∈ actualPlane s) :
    U.mulVec v ∈ actualPlane (transportState compact Index U s) := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
  apply Submodule.mem_span_pair.mpr
  refine ⟨a, b, ?_⟩
  rw [producedAnchor_transport U hU hs, responseVector_covariant U hU hs,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Fixing the entering anchor already preserves the same actual plane, even
when determinant phase and indexed content move under the required transport. -/
-- Review role: MAIN | ActualBoundaryPhasePlane.actualPlane_invariant_of_input_anchor_fixed
theorem actualPlane_invariant_of_input_anchor_fixed (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (hu : U.mulVec s.direction = s.direction)
    {v : Vec} (hv : v ∈ actualPlane s) : U.mulVec v ∈ actualPlane s := by
  have ht := transportState_admitted compact Index U hU hs
  have hp : actualPlane (transportState compact Index U s) = actualPlane s :=
    actualPlane_descends_input_anchor ht hs hu
  rw [← hp]
  exact actualPlane_transport_mem U hU hs hv

/-- The actual radial/response plane descends to the horizontal boundary data,
forgetting the entering anchor, extra content, and detached phase coordinate. -/
-- Review role: MAIN | ActualBoundaryPhasePlane.actualPlane_descends_horizontal
theorem actualPlane_descends_horizontal {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (hh : ∀ v, Horizontal (producedAnchor s) v ↔ Horizontal (producedAnchor t) v) :
    actualPlane s = actualPlane t := by
  rw [actualPlane_eq_phasePlane hs, actualPlane_eq_phasePlane ht]
  exact phasePlane_eq_of_horizontal_eq (producedAnchor_normSq hs)
    (producedAnchor_normSq ht) hh

/-- Any real metric transport preserving the actual horizontal boundary data
preserves this same actual phase plane. -/
-- Review role: MAIN | ActualBoundaryPhasePlane.actualPlane_preserved_boundary
theorem actualPlane_preserved_boundary {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hh : ∀ x, Horizontal (producedAnchor s) x ↔ Horizontal (producedAnchor s) (U x))
    {v : Vec} : v ∈ actualPlane s ↔ U v ∈ actualPlane s := by
  rw [actualPlane_eq_phasePlane hs]
  exact phasePlane_transport (producedAnchor_normSq hs)
    (producedAnchor_normSq hs) U hmetric hh

end Drk.FPL.ActualBoundaryPhasePlane
