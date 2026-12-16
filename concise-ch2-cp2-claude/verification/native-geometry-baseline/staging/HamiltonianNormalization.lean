import Concise.SignedCarrier

/-! Scalar normalization audit for CDI 3403–3405, under the local convention
of CDI 1511–1516 and 1774–1791: h(s,s)=ε B and h(n,n)=ε.
The later signed-polarity convention diag(1,ε,ε) is globally rescaled here to
match that earlier convention. This file proves a scalar correction and a
counterexample to the printed scalar equality, not to the whole Hamiltonian
identity. The central skew-adjoint example has only a vertical lift action;
its projective residual is zero. No differential-form or moment-map theorem
is asserted. Complex-field, module and Hermitian interpretation foundations
remain explicit; no new axiom or certificate-membership claim is introduced. -/
noncomputable section
namespace Concise.HamiltonianNormalizationDraft
open HermitianCycles

/-- The scalar consequence of signed normalization; no positivity is needed. -/
theorem normalized_scalar_ratio (ε s a d : ℂ) (hε : ε ^ 2 = 1)
    (hn : s * d = ε) : a / d = ε * (s * a) := by
  have hε0 : ε ≠ 0 := by
    intro he
    rw [he] at hε
    norm_num at hε
  have hd : d ≠ 0 := by
    intro he
    apply hε0
    rw [he, mul_zero] at hn
    exact hn.symm
  apply (div_eq_iff hd).2
  calc
    a = (ε ^ 2) * a := by rw [hε, one_mul]
    _ = ε * (s * d) * a := by rw [hn]; ring
    _ = (ε * (s * a)) * d := by ring

/-- For any scaled normalized lift and linear operator, the ratio has the
factor ε. The hypotheses are only the actual scaling and normalization laws. -/
theorem normalized_lift_ratio {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : V → V → ℂ)
    (hscale : ∀ (c : ℂ) (x y : V), h (c • x) (c • y) = c * star c * h x y)
    (A : V →ₗ[ℂ] V) (ε c : ℂ) (z n : V) (hε : ε ^ 2 = 1)
    (hlift : n = c • z) (hnorm : h n n = ε) :
    h (A z) z / h z z = ε * h (A n) n := by
  subst n
  rw [hscale] at hnorm
  rw [map_smul, hscale]
  exact normalized_scalar_ratio ε (c * star c) (h (A z) z) (h z z) hε hnorm

/-- Local source sign, before the later global-form convention change. -/
def sign (compact : Bool) : ℂ := if compact then 1 else -1

def sourceForm (compact : Bool) (x y : Homogeneous) : ℂ :=
  sign compact * signedHermitian compact x y

theorem sign_sq (compact : Bool) : sign compact ^ 2 = 1 := by
  cases compact <;> norm_num [sign]

theorem sourceForm_coordinates (compact : Bool) (x y : Homogeneous) :
    sourceForm compact x y = sign compact * x 0 * star (y 0) +
      x 1 * star (y 1) + x 2 * star (y 2) := by
  cases compact <;> simp [sourceForm, sign, signedHermitian] <;> ring

theorem sourceForm_affine (compact : Bool) (u v : Affine) :
    sourceForm compact (affineLift u) (affineLift v) =
      sign compact * signedDenominator compact u v := by
  rw [sourceForm, affine_pairing]

theorem sourceForm_smul (compact : Bool) (a b : ℂ) (x y : Homogeneous) :
    sourceForm compact (a • x) (b • y) = a * star b * sourceForm compact x y := by
  rw [sourceForm, signedHermitian_smul, sourceForm]
  ring

/-- Specialization to the actual rank-three signed form in the local source convention. -/
theorem source_normalized_lift_ratio (compact : Bool)
    (A : Homogeneous →ₗ[ℂ] Homogeneous) (c : ℂ) (z n : Homogeneous)
    (hlift : n = c • z) (hnorm : sourceForm compact n n = sign compact) :
    sourceForm compact (A z) z / sourceForm compact z z =
      sign compact * sourceForm compact (A n) n :=
  normalized_lift_ratio (sourceForm compact) (fun a x y => sourceForm_smul compact a a x y)
    A (sign compact) c z n (sign_sq compact) hlift hnorm

/-- Exactly the source's displayed signed unitary Lie algebra condition. -/
def SourceSkewAdjoint (compact : Bool) (A : Homogeneous →ₗ[ℂ] Homogeneous) : Prop :=
  ∀ x y, sourceForm compact (A x) y + sourceForm compact x (A y) = 0

def central : Homogeneous →ₗ[ℂ] Homogeneous :=
  Complex.I • (LinearMap.id : Homogeneous →ₗ[ℂ] Homogeneous)

theorem central_vertical (x : Homogeneous) : central x = Complex.I • x := rfl

theorem central_left_pairing (compact : Bool) (x y : Homogeneous) :
    sourceForm compact (central x) y = Complex.I * sourceForm compact x y := by
  have h := sourceForm_smul compact Complex.I 1 x y
  simpa only [one_smul, star_one, mul_one, central_vertical] using h

theorem central_skewAdjoint (compact : Bool) : SourceSkewAdjoint compact central := by
  intro x y
  rw [central_left_pairing, central_vertical]
  have h := sourceForm_smul compact 1 Complex.I x y
  simp only [one_smul, one_mul] at h
  rw [h]
  simp

/-- The lift action is central, so its projective/horizontal residual vanishes.
This algebraic fact prevents using the example to refute the Hamiltonian theorem. -/
theorem central_residual_zero (compact : Bool) (x : Homogeneous)
    (hx : sourceForm compact x x ≠ 0) :
    central x - (sourceForm compact (central x) x / sourceForm compact x x) • x = 0 := by
  rw [central_left_pairing, mul_div_cancel_right₀ _ hx, central_vertical, sub_self]

def base : Homogeneous := ![1, 0, 0]

theorem base_affine : base = affineLift (0 : Affine) := rfl

theorem base_denominator : signedDenominator false (0 : Affine) 0 = 1 := by
  simp [signedDenominator, Drk.FPL.KernelJetCarrier.overlap]

/-- At the origin the actual B^(-1/2) normalized affine lift is exactly base. -/
theorem base_is_normalized_lift :
    base = (((Real.sqrt (signedDenominator false (0 : Affine) 0).re)⁻¹ : ℝ) : ℂ) •
      affineLift (0 : Affine) := by
  rw [base_denominator]
  simpa only [Complex.one_re, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul] using base_affine

theorem base_legal : 0 < (signedDenominator false (0 : Affine) 0).re := by
  rw [base_denominator]
  norm_num

theorem base_normalized : sourceForm false base base = -1 := by
  simp [sourceForm, sign, signedHermitian, base]

theorem base_pairing : sourceForm false (central base) base = -Complex.I := by
  rw [central_left_pairing, base_normalized]
  ring

theorem base_ratio : sourceForm false (central base) base / sourceForm false base base =
    Complex.I := by
  rw [base_pairing, base_normalized]
  simp

/-- Counterexample only to the missing-ε equality at CDI 3403–3405. The point
is the legal ball origin, the lift has h(n,n)=-1, and A is genuinely skew-adjoint. -/
theorem printed_scalar_equality_false :
    sourceForm false (central base) base ≠
      sourceForm false (central base) base / sourceForm false base base := by
  rw [base_ratio, base_pairing]
  intro h
  have hIm := congrArg Complex.im h
  norm_num at hIm

/-- All counterexample guards are discharged; none is a supplied assumption. -/
theorem normalized_counterexample :
    SourceSkewAdjoint false central ∧
    base = affineLift (0 : Affine) ∧
    0 < (signedDenominator false (0 : Affine) 0).re ∧
    sourceForm false base base = sign false ∧
    sourceForm false (central base) base ≠
      sourceForm false (central base) base / sourceForm false base base := by
  exact ⟨central_skewAdjoint false, base_affine, base_legal,
    by simpa only [sign] using base_normalized, printed_scalar_equality_false⟩

end Concise.HamiltonianNormalizationDraft
