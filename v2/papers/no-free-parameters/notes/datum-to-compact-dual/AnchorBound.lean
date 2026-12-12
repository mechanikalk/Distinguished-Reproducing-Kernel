import Drk.Papers.NoFreeParameters.ActualGeneratedCarrier

/-!
Short anchor proof for the single-pair tangent action in the explanatory paper.
The shift is the trace of the pair block. No trace balance or independence of
the two input columns is used. Unit length refers to the Hermitian norm.
-/

noncomputable section
namespace Drk.FPL.AnchorBound

open Matrix CommutatorSelection

variable {n : Type*} [Fintype n]

private theorem hermitian_square (x : n → ℂ) :
    star x ⬝ᵥ x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
  simp [dotProduct, Complex.normSq_eq_conj_mul_self]

private theorem unit_overlap_bound (x y : n → ℂ)
    (hx : ∑ i, Complex.normSq (x i) = 1)
    (hy : ∑ i, Complex.normSq (y i) = 1) :
    ‖star x ⬝ᵥ y‖ ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖x i‖) (fun i => ‖y i‖)
  simp only [← Complex.normSq_eq_norm_sq, hx, hy, one_mul] at h
  calc
    ‖star x ⬝ᵥ y‖ ≤ ∑ i, ‖star (x i) * y i‖ :=
      norm_sum_le _ (fun i => star (x i) * y i)
    _ = ∑ i, ‖x i‖ * ‖y i‖ := by simp only [norm_mul, norm_star]
    _ ≤ 1 := by nlinarith

variable [DecidableEq n]

private theorem unit_image (Q : Matrix n n ℂ) (hQ : Qᴴ * Q = 1)
    (x : n → ℂ) (hx : ∑ i, Complex.normSq (x i) = 1) :
    ∑ i, Complex.normSq ((Q *ᵥ x) i) = 1 := by
  have h : star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = star x ⬝ᵥ x := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hQ, one_mulVec]
  rw [hermitian_square, hermitian_square, hx] at h
  exact Complex.ofReal_injective h

/-- A unit entering anchor reads twice the scalar shift on its own output. -/
theorem anchor_reading (u v : n → ℂ) (hu : ∑ i, Complex.normSq (u i) = 1) :
    star u ⬝ᵥ (tangentGenerator u v *ᵥ u) = 2 * (pairBlock u v).trace := by
  have ht : (pairBlock u v).trace = star v ⬝ᵥ u - star u ⬝ᵥ v := by
    simp [pairBlock, Matrix.trace, Matrix.diag, dotProduct, Finset.sum_sub_distrib, mul_comm]
  have h : star u ⬝ᵥ u = 1 := by rw [hermitian_square, hu, Complex.ofReal_one]
  rw [tangentGenerator, add_mulVec, smul_mulVec, one_mulVec, pairBlock_mulVec]
  change star u ⬝ᵥ ((star v ⬝ᵥ u) • u - (star u ⬝ᵥ u) • v +
    (pairBlock u v).trace • u) = _
  rw [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, h, ht]
  simp only [smul_eq_mul]
  ring

/-- A unitary event bounds the magnitude of the shift by one half. -/
theorem shift_le_half (u v : n → ℂ) (hu : ∑ i, Complex.normSq (u i) = 1)
    (hQ : (tangentGenerator u v)ᴴ * tangentGenerator u v = 1) :
    ‖(pairBlock u v).trace‖ ≤ 1 / 2 := by
  have h := unit_overlap_bound u _ hu (unit_image _ hQ u hu)
  rw [anchor_reading u v hu, norm_mul] at h
  norm_num at h
  linarith

/-- A unit direction missed by both readings would need a shift of modulus one. -/
theorem no_perpendicular_unit (u v : n → ℂ) (hu : ∑ i, Complex.normSq (u i) = 1)
    (hQ : (tangentGenerator u v)ᴴ * tangentGenerator u v = 1)
    (e : n → ℂ) (he : ∑ i, Complex.normSq (e i) = 1)
    (hue : star u ⬝ᵥ e = 0) (hve : star v ⬝ᵥ e = 0) : False := by
  have hstep : tangentGenerator u v *ᵥ e = (pairBlock u v).trace • e := by
    rw [tangentGenerator, add_mulVec, smul_mulVec, one_mulVec, pairBlock_mulVec]
    change (star v ⬝ᵥ e) • u - (star u ⬝ᵥ e) • v + _ = _
    simp [hue, hve]
  have h := unit_image _ hQ e he
  simp only [hstep, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
    ← Finset.mul_sum, he, mul_one] at h
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [shift_le_half u v hu hQ, norm_nonneg (pairBlock u v).trace]

/-- Apply the short bound to the exact predecessor supplied by admission. -/
theorem of_admitted_state (compact : Bool) (m : ℕ) {S : Type*}
    (u v : GlobalReturnSelection.Coordinate m)
    (kernelIn : S → GlobalReturnSelection.Kernel m)
    (extra : S → Prop) (next : S → S)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    {s : S} (hs : D.admitted s) (hu : ∑ i, Complex.normSq (u i) = 1) :
    ‖(pairBlock u v).trace‖ ≤ 1 / 2 ∧
      ¬ ∃ e : Fin m → ℂ, (∑ i, Complex.normSq (e i)) = 1 ∧
        star u ⬝ᵥ e = 0 ∧ star v ⬝ᵥ e = 0 := by
  obtain ⟨p, hp, hout⟩ := D.prior hs
  have hQ := ActualGeneratedCarrier.unitary_of_actual_output
    compact m u v kernelIn extra next (D.carries hp).1 hout
  refine ⟨shift_le_half u v hu hQ, ?_⟩
  rintro ⟨e, he, hue, hve⟩
  exact no_perpendicular_unit u v hu hQ e he hue hve

omit [DecidableEq n] in
/-- If both readings miss no unit vector, their joint map into two complex
coordinates is injective. This part does not use the formula for the event. -/
theorem dimension_of_no_perpendicular_unit (u v : n → ℂ)
    (h : ¬ ∃ e : n → ℂ, (∑ i, Complex.normSq (e i)) = 1 ∧
      star u ⬝ᵥ e = 0 ∧ star v ⬝ᵥ e = 0) : Fintype.card n ≤ 2 := by
  let R : Matrix (Fin 2) n ℂ := Matrix.of ![star u, star v]
  have hinj : Function.Injective R.mulVecLin := by
    intro x y hxy
    have hzero : R.mulVecLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h₁ : star u ⬝ᵥ (x - y) = 0 := congrFun hzero 0
    have h₂ : star v ⬝ᵥ (x - y) = 0 := congrFun hzero 1
    by_contra hne
    let a := ∑ i, Complex.normSq ((x - y) i)
    have hpos : 0 < a := by
      apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact ⟨i, Finset.mem_univ i, lt_of_le_of_ne (Complex.normSq_nonneg _)
        (Ne.symm (mt Complex.normSq_eq_zero.mp (sub_ne_zero.mpr hi)))⟩
    let c : ℂ := ↑(Real.sqrt (a⁻¹))
    apply h
    refine ⟨c • (x - y), ?_, by rw [dotProduct_smul, h₁, smul_zero],
      by rw [dotProduct_smul, h₂, smul_zero]⟩
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]
    change Complex.normSq c * a = 1
    unfold c
    rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hinj

/-- The unit anchor and an admitted state suffice for the short upper bound. -/
theorem dimension_le_two (compact : Bool) (m : ℕ) {S : Type*}
    (u v : GlobalReturnSelection.Coordinate m)
    (kernelIn : S → GlobalReturnSelection.Kernel m)
    (extra : S → Prop) (next : S → S)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    {s : S} (hs : D.admitted s) (hu : ∑ i, Complex.normSq (u i) = 1) : m ≤ 2 := by
  simpa only [Fintype.card_fin] using dimension_of_no_perpendicular_unit u v
    (of_admitted_state compact m u v kernelIn extra next D hs hu).2

end Drk.FPL.AnchorBound
