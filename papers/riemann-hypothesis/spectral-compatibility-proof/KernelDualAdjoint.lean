import ArithmeticKernelReturn

/-! Adjoint calculation for the positive degree-preserving dual map already
given in main-dual-map-reproduction-preservation.tex, equation (finiteD).
The pairings use the evaluated section moments, not independently chosen norms.
These scalar identities apply to the common monomial channels z1^m, m <= 3.
They do not identify the whole arithmetic radial germ with a section. -/

namespace CompactDualSpectrum

noncomputable def dualMinusMoment (m : Fin 4) : ℝ :=
  angularMoment m.val * noncompactRadialMoment m.val

noncomputable def dualPlusMoment (m : Fin 4) : ℝ :=
  angularMoment m.val * compactRadialMoment m

noncomputable def dualSectionFactor (m : Fin 4) : ℝ :=
  Real.sqrt (dualMinusMoment m / dualPlusMoment m)

theorem dualSection_moments_pos (m : Fin 4) :
    0 < dualMinusMoment m ∧ 0 < dualPlusMoment m := by
  fin_cases m <;>
    norm_num [dualMinusMoment, dualPlusMoment, angular_moment,
      noncompact_radial_moment, compact_radial_moment]

theorem dualSectionFactor_pos (m : Fin 4) : 0 < dualSectionFactor m :=
  Real.sqrt_pos.mpr (div_pos (dualSection_moments_pos m).1
    (dualSection_moments_pos m).2)

theorem dualSectionFactor_moments (m : Fin 4) :
    dualSectionFactor m ^ 2 * dualPlusMoment m = dualMinusMoment m := by
  rw [dualSectionFactor, Real.sq_sqrt (le_of_lt
    (div_pos (dualSection_moments_pos m).1 (dualSection_moments_pos m).2))]
  exact div_mul_cancel₀ _ (ne_of_gt (dualSection_moments_pos m).2)

theorem dualSectionFactor_squared_values (m : Fin 4) :
    dualSectionFactor m ^ 2 = ![1, 1, 1 / 2, 1 / 10] m := by
  rw [dualSectionFactor, Real.sq_sqrt (le_of_lt
    (div_pos (dualSection_moments_pos m).1 (dualSection_moments_pos m).2))]
  fin_cases m <;>
    norm_num [dualMinusMoment, dualPlusMoment, angular_moment,
      noncompact_radial_moment, compact_radial_moment]

/-- In the source and target orthonormal monomial frames the same map has
coefficient one. This supplies the graph coordinates used below. -/
theorem dualSectionFactor_normalized (m : Fin 4) :
    dualSectionFactor m * Real.sqrt (dualPlusMoment m) /
      Real.sqrt (dualMinusMoment m) = 1 := by
  have hp := ne_of_gt (Real.sqrt_pos.mpr (dualSection_moments_pos m).2)
  have hm := ne_of_gt (Real.sqrt_pos.mpr (dualSection_moments_pos m).1)
  rw [dualSectionFactor, Real.sqrt_div (le_of_lt (dualSection_moments_pos m).1),
    div_mul_cancel₀ _ hp, div_self hm]

/-- With the pairing linear in its second entry, the adjoint is division
by the same positive moment factor used in the forward map. -/
theorem dualSection_adjoint_pairing (m : Fin 4) (x y : ℂ) :
    (dualPlusMoment m : ℂ) * star ((dualSectionFactor m : ℂ) * x) * y =
      (dualMinusMoment m : ℂ) * star x * (y / (dualSectionFactor m : ℂ)) := by
  have hq : (dualSectionFactor m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (dualSectionFactor_pos m))
  have hm : (dualSectionFactor m : ℂ) ^ 2 * (dualPlusMoment m : ℂ) =
      (dualMinusMoment m : ℂ) := by exact_mod_cast dualSectionFactor_moments m
  rw [← hm]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  field_simp

/-- The geometric conversion and its calculated adjoint close without an
arithmetic parameter or a supplied preservation premise. -/
theorem dualSection_adjoint_closure (m : Fin 4) (x : ℂ) :
    ((dualSectionFactor m : ℂ) * x) / (dualSectionFactor m : ℂ) = x := by
  have hq : (dualSectionFactor m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (dualSectionFactor_pos m))
  field_simp

/-- Insert the existing packet character into the same forward map. Its
adjoint is calculated from the same pairing; no new return coefficient is chosen. -/
theorem dualSection_scaled_adjoint_pairing (m : Fin 4) (s : ℂ) (t : ℝ) (x y : ℂ) :
    (dualPlusMoment m : ℂ) *
        star ((arithmeticPacketFrame s t) 0 0 * (dualSectionFactor m : ℂ) * x) * y =
      (dualMinusMoment m : ℂ) * star x *
        (star ((arithmeticPacketFrame s t) 0 0) * y / (dualSectionFactor m : ℂ)) := by
  calc
    _ = (dualPlusMoment m : ℂ) * star ((dualSectionFactor m : ℂ) * x) *
        (star ((arithmeticPacketFrame s t) 0 0) * y) := by
      simp only [star_mul]
      ring
    _ = _ := dualSection_adjoint_pairing m x _

/-- Evaluate adjoint-after-forward before imposing closure. -/
theorem dualSection_scaled_adjoint_loop (m : Fin 4) (s : ℂ) (t : ℝ) (x : ℂ) :
    star ((arithmeticPacketFrame s t) 0 0) *
        ((arithmeticPacketFrame s t) 0 0 * (dualSectionFactor m : ℂ) * x) /
        (dualSectionFactor m : ℂ) =
      (Complex.normSq ((arithmeticPacketFrame s t) 0 0) : ℂ) * x := by
  have hq : (dualSectionFactor m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (dualSectionFactor_pos m))
  rw [Complex.normSq_eq_conj_mul_self]
  field_simp
  simp only [Complex.star_def]
  ring

/-- The reciprocal packet return uses its already computed other entry.
Its inverse loop closes for every parameter, using c * conjugate(d) = 1. -/
theorem dualSection_reciprocal_loop (m : Fin 4) (s : ℂ) (t : ℝ) (x : ℂ) :
    star ((arithmeticPacketFrame s t) 1 1) *
        ((arithmeticPacketFrame s t) 0 0 * (dualSectionFactor m : ℂ) * x) /
        (dualSectionFactor m : ℂ) = x := by
  calc
    _ = ((arithmeticPacketFrame s t) 0 0 * star ((arithmeticPacketFrame s t) 1 1)) *
        (((dualSectionFactor m : ℂ) * x) / (dualSectionFactor m : ℂ)) := by ring
    _ = x := by rw [arithmeticPacketFrame_reciprocal_pairing,
      dualSection_adjoint_closure, one_mul]

/-- Only this one nonzero mode and one nonidentity scale are tested. -/
theorem dualSection_scaled_adjoint_closure_iff (m : Fin 4) (s : ℂ) {t : ℝ}
    (ht : t ≠ 0) (x : ℂ) (hx : x ≠ 0) :
    (star ((arithmeticPacketFrame s t) 0 0) *
        ((arithmeticPacketFrame s t) 0 0 * (dualSectionFactor m : ℂ) * x) /
        (dualSectionFactor m : ℂ) = x) ↔ s.re = 1 / 2 := by
  rw [dualSection_scaled_adjoint_loop]
  have hnorm : Complex.normSq ((arithmeticPacketFrame s t) 0 0) =
      ‖Complex.exp ((s - 1 / 2) * (t : ℂ))‖ ^ 2 := by
    simp [arithmeticPacketFrame_from_response_jet, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  constructor
  · intro h
    have hc : ((‖Complex.exp ((s - 1 / 2) * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) = 1 :=
      mul_right_cancel₀ hx (by simpa using h)
    have hr : ‖Complex.exp ((s - 1 / 2) * (t : ℂ))‖ ^ 2 = 1 := by exact_mod_cast hc
    apply (character_unit_norm_iff s ht).mp
    nlinarith [norm_nonneg (Complex.exp ((s - 1 / 2) * (t : ℂ)))]
  · intro hs
    rw [(character_unit_norm_iff s ht).mpr hs]
    norm_num

/-- Compare the calculated dual inverse with the positive adjoint on the
same forward state, rather than supplying a separate adjointness axiom. -/
theorem dualSection_adjoint_eq_reciprocal_iff (m : Fin 4) (s : ℂ) {t : ℝ}
    (ht : t ≠ 0) (x : ℂ) (hx : x ≠ 0) :
    (star ((arithmeticPacketFrame s t) 0 0) *
        ((arithmeticPacketFrame s t) 0 0 * (dualSectionFactor m : ℂ) * x) /
        (dualSectionFactor m : ℂ) =
      star ((arithmeticPacketFrame s t) 1 1) *
        ((arithmeticPacketFrame s t) 0 0 * (dualSectionFactor m : ℂ) * x) /
        (dualSectionFactor m : ℂ)) ↔ s.re = 1 / 2 := by
  rw [dualSection_reciprocal_loop]
  exact dualSection_scaled_adjoint_closure_iff m s ht x hx

/-- The graph projection of the dual map on one normalized source/target
mode. Both diagonal kernels and the cross kernels occur in this one matrix. -/
noncomputable def jointSectionProjection : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

theorem jointSectionProjection_hermitian :
    jointSectionProjection.conjTranspose = jointSectionProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jointSectionProjection, Matrix.conjTranspose_apply]

theorem jointSectionProjection_reproduces :
    jointSectionProjection * jointSectionProjection = jointSectionProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jointSectionProjection]

/-- The existing character acts on the whole coupled mode, not just one of
its readouts. This does not assert admission of the full arithmetic germ. -/
noncomputable def jointSectionAction (s : ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (arithmeticPacketFrame s t) 0 0 • jointSectionProjection

theorem jointSectionAction_on_graph (s : ℂ) (t : ℝ) (x : ℂ) :
    (jointSectionAction s t).mulVec ![x, x] =
      ![(arithmeticPacketFrame s t) 0 0 * x, (arithmeticPacketFrame s t) 0 0 * x] := by
  funext i
  fin_cases i <;>
    simp [jointSectionAction, jointSectionProjection, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

theorem jointSectionAction_adjoint_return (s : ℂ) (t : ℝ) :
    (jointSectionAction s t).conjTranspose * jointSectionAction s t =
      (Complex.normSq ((arithmeticPacketFrame s t) 0 0) : ℂ) • jointSectionProjection := by
  rw [jointSectionAction, Matrix.conjTranspose_smul, jointSectionProjection_hermitian,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, jointSectionProjection_reproduces,
    Complex.normSq_eq_conj_mul_self]
  rfl

theorem jointSectionAction_closure_iff (s : ℂ) {t : ℝ} (ht : t ≠ 0) :
    (jointSectionAction s t).conjTranspose * jointSectionAction s t = jointSectionProjection ↔
      s.re = 1 / 2 := by
  rw [jointSectionAction_adjoint_return]
  have hnorm : Complex.normSq ((arithmeticPacketFrame s t) 0 0) =
      ‖Complex.exp ((s - 1 / 2) * (t : ℂ))‖ ^ 2 := by
    simp [arithmeticPacketFrame_from_response_jet, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) h
    norm_num [jointSectionProjection] at he
    rw [hnorm] at he
    apply (character_unit_norm_iff s ht).mp
    nlinarith [norm_nonneg (Complex.exp ((s - 1 / 2) * (t : ℂ)))]
  · intro hs
    rw [hnorm, (character_unit_norm_iff s ht).mpr hs]
    norm_num

/-- The common constant section has unit moment on both readings. -/
theorem dualSection_constant_normalization :
    dualMinusMoment 0 = 1 ∧ dualPlusMoment 0 = 1 ∧ dualSectionFactor 0 = 1 := by
  norm_num [dualMinusMoment, dualPlusMoment, dualSectionFactor, angular_moment,
    noncompact_radial_moment, compact_radial_moment]

/-- Read the constant coefficient in the two normalized constant-section
coordinates. This is a scalar observable, not an embedding of the full germ. -/
noncomputable def jointSectionReadout (f : PowerSeries ℂ) : Fin 2 → ℂ :=
  ![PowerSeries.coeff 0 f, PowerSeries.coeff 0 f]

theorem arithmeticRoot_jointSection_normalized (r : ArithmeticRoot) :
    jointSectionReadout (arithmeticKernelReadout (rootVector r)) = ![1, 1] := by
  simp [jointSectionReadout, arithmeticKernelReadout_normalized]

/-- Evaluate the existing root recursion, then take its common section
readout. This derives the forward action without a new root-admission input. -/
theorem arithmeticRoot_jointSection_forward (r : ArithmeticRoot) (t : ℝ) (n : ℕ) :
    jointSectionReadout (noncompactKernelResponseStep^[n]
      (noncompactCoefficient, arithmeticKernelReadout (rootScale t (rootVector r)))).2 =
    (jointSectionAction r.val t).mulVec
      (jointSectionReadout (arithmeticKernelReadout (rootVector r))) := by
  rw [arithmeticRoot_jointSection_normalized, jointSectionAction_on_graph]
  simp [jointSectionReadout, arithmeticRoot_scaled_joint_return,
    arithmeticPacketFrame_from_response_jet]

/-- Apply the calculated positive adjoint to that actual forward readout.
Its return coefficient is the squared modulus of the response returned by
the same recursion, not an independently supplied scalar. -/
theorem arithmeticRoot_jointSection_adjoint_return
    (r : ArithmeticRoot) (t : ℝ) (n : ℕ) :
    let returned := noncompactKernelResponseStep^[n]
      (noncompactCoefficient, arithmeticKernelReadout (rootScale t (rootVector r)))
    (jointSectionAction r.val t).conjTranspose.mulVec (jointSectionReadout returned.2) =
      ![(Complex.normSq (PowerSeries.coeff 0 returned.2) : ℂ),
        (Complex.normSq (PowerSeries.coeff 0 returned.2) : ℂ)] := by
  dsimp only
  rw [arithmeticRoot_jointSection_forward, Matrix.mulVec_mulVec,
    jointSectionAction_adjoint_return, arithmeticRoot_jointSection_normalized]
  funext i
  fin_cases i <;>
    simp [jointSectionProjection, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      arithmeticRoot_scaled_joint_return, arithmeticPacketFrame_from_response_jet] <;> ring

/-- Compare the adjoint readout with the maintained kernel coefficient from
the same returned state. No separate return or Gram-preservation field occurs. -/
theorem arithmeticRoot_jointSection_return_identification_iff
    (r : ArithmeticRoot) {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    let returned := noncompactKernelResponseStep^[n]
      (noncompactCoefficient, arithmeticKernelReadout (rootScale t (rootVector r)))
    ((jointSectionAction r.val t).conjTranspose.mulVec
        (jointSectionReadout returned.2) =
      ![(returned.1 0 : ℂ), (returned.1 0 : ℂ)]) ↔ r.val.re = 1 / 2 := by
  dsimp only
  rw [arithmeticRoot_jointSection_adjoint_return,
    noncompactKernelResponseStep_recursion]
  have hnorm : Complex.normSq ((arithmeticPacketFrame r.val t) 0 0) =
      Complex.normSq (PowerSeries.coeff 0
        (arithmeticKernelReadout (rootScale t (rootVector r)))) := by
    simp [arithmeticPacketFrame_from_response_jet, rootScale_character,
      arithmeticKernelReadout_normalized]
  have hclosure := dualSection_scaled_adjoint_closure_iff 0 r.val ht (1 : ℂ) one_ne_zero
  rw [dualSection_scaled_adjoint_loop, mul_one, hnorm] at hclosure
  constructor
  · intro h
    apply hclosure.mp
    have h0 := congrFun h 0
    simpa [noncompactCoefficient] using h0
  · intro h
    have hunit := hclosure.mpr h
    simpa [noncompactCoefficient] using congrArg (fun x : ℂ => ![x, x]) hunit

end CompactDualSpectrum

#print axioms CompactDualSpectrum.dualSectionFactor_moments
#print axioms CompactDualSpectrum.dualSectionFactor_squared_values
#print axioms CompactDualSpectrum.dualSectionFactor_normalized
#print axioms CompactDualSpectrum.dualSection_adjoint_pairing
#print axioms CompactDualSpectrum.dualSection_adjoint_closure
#print axioms CompactDualSpectrum.dualSection_scaled_adjoint_pairing
#print axioms CompactDualSpectrum.dualSection_scaled_adjoint_loop
#print axioms CompactDualSpectrum.dualSection_reciprocal_loop
#print axioms CompactDualSpectrum.dualSection_scaled_adjoint_closure_iff
#print axioms CompactDualSpectrum.dualSection_adjoint_eq_reciprocal_iff
#print axioms CompactDualSpectrum.jointSectionProjection_hermitian
#print axioms CompactDualSpectrum.jointSectionProjection_reproduces
#print axioms CompactDualSpectrum.jointSectionAction_on_graph
#print axioms CompactDualSpectrum.jointSectionAction_adjoint_return
#print axioms CompactDualSpectrum.jointSectionAction_closure_iff
#print axioms CompactDualSpectrum.dualSection_constant_normalization
#print axioms CompactDualSpectrum.arithmeticRoot_jointSection_normalized
#print axioms CompactDualSpectrum.arithmeticRoot_jointSection_forward
#print axioms CompactDualSpectrum.arithmeticRoot_jointSection_adjoint_return
#print axioms CompactDualSpectrum.arithmeticRoot_jointSection_return_identification_iff
