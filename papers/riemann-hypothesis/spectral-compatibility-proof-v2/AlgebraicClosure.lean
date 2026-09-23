import SpectralCompatibility
import KernelRootConstruction
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Extracted from algebraic/compact-dual-invariants/tex/main.tex:
the denominator residual, the signed radial two-jet calculation, and finite
Hermitian packet operators. Arithmetic-root admission remains an endpoint premise.
The radial identities concern differential expressions, not operator domains. -/

namespace CompactDualSpectrum

noncomputable def denominatorGramCorrection (b : ℝ) : ℝ := b⁻¹

noncomputable def denominatorResidual (b : ℝ) (s : ℂ) : ℝ :=
  ‖(b : ℂ) ^ (-s)‖ ^ 2 / denominatorGramCorrection b

/-- The source's correction is a definition; this theorem calculates its residual. -/
theorem denominatorResidual_formula {b : ℝ} (hb : 0 < b) (s : ℂ) :
    denominatorResidual b s = b ^ (1 - 2 * s.re) := by
  rw [denominatorResidual, denominatorGramCorrection,
    Complex.norm_cpow_eq_rpow_re_of_pos hb, Complex.neg_re,
    Real.rpow_def_of_pos hb, div_inv_eq_mul, Real.rpow_def_of_pos hb]
  calc
    _ = Real.exp (Real.log b * -s.re) * Real.exp (Real.log b * -s.re) *
        Real.exp (Real.log b) := by rw [Real.exp_log hb, pow_two]
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem denominatorResidual_mul {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (s : ℂ) :
    denominatorResidual (b * c) s = denominatorResidual b s * denominatorResidual c s := by
  simp only [denominatorResidual_formula (mul_pos hb hc) s,
    denominatorResidual_formula hb s, denominatorResidual_formula hc s]
  exact Real.mul_rpow hb.le hc.le

/-- One denominator of positive norm different from one already suffices. -/
theorem denominatorResidual_one_iff {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (s : ℂ) :
    denominatorResidual b s = 1 ↔ s.re = 1 / 2 := by
  have hlog : Real.log b ≠ 0 := by
    intro h
    have := congrArg Real.exp h
    rw [Real.exp_log hb, Real.exp_zero] at this
    exact hb1 this
  rw [denominatorResidual_formula hb, Real.rpow_def_of_pos hb]
  constructor
  · intro h
    have hz : Real.log b * (1 - 2 * s.re) = 0 := by simpa using h
    have := (mul_eq_zero.mp hz).resolve_left hlog
    linarith
  · intro h
    simp [h]

/-- The source's all-denominator statement, without adding a carrier interface. -/
theorem denominatorResidual_all_iff {M : Type*} (N : M → ℝ)
    (hpositive : ∀ a, 0 < N a) (hnontrivial : ∃ a, N a ≠ 1) (s : ℂ) :
    (∀ a, denominatorResidual (N a) s = 1) ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hnontrivial
    exact (denominatorResidual_one_iff (hpositive a) ha s).mp (h a)
  · intro h a
    rw [denominatorResidual_formula (hpositive a), h]
    norm_num

/-- The denominator criterion joins the existing signed spectral criterion. -/
theorem denominatorResidual_one_iff_spectral_compatibility {b : ℝ}
    (hb : 0 < b) (hb1 : b ≠ 1) (s : ℂ) :
    denominatorResidual b s = 1 ↔ casimir s ∈ radialAxis :=
  (denominatorResidual_one_iff hb hb1 s).trans (casimir_mem_radialAxis_iff s).symm

/-- Arithmetic coverage is proved upstream. Only native residual closure at
the zeta roots remains an input; companion-factor-only roots are not required. -/
theorem riemannHypothesis_of_denominator_residual {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1)
    (hclosed : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      denominatorResidual b r.val = 1) : RiemannHypothesis := by
  intro s hz hnontrivial _
  obtain ⟨hs, hxi⟩ := arithmetic_coverage hz hnontrivial
  let r : ArithmeticRoot := ⟨s, hs, hxi⟩
  exact (denominatorResidual_one_iff hb hb1 s).mp (hclosed r hz)

/-- The remaining scalar input is exactly RH, not a stronger global Gram condition.
This equivalence audits the endpoint; it does not prove either side outright. -/
theorem denominator_residual_at_zeta_roots_iff_RH {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) :
    (∀ r : ArithmeticRoot, riemannZeta r.val = 0 → denominatorResidual b r.val = 1) ↔
      RiemannHypothesis := by
  constructor
  · exact riemannHypothesis_of_denominator_residual hb hb1
  · intro hRH r hz
    apply (denominatorResidual_one_iff hb hb1 r.val).mpr
    apply hRH r.val hz
    · rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      norm_num at hre
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hpos := r.property.1.1
      linarith
    · intro h
      have hlt := r.property.1.2
      simp [h] at hlt

/-! The radial coordinate is `x = norm(u)^2`; it is not the arithmetic s.
`p1,p2` are the first two derivatives in t = eps*x/(1+eps*x). -/

noncomputable def radialBandCoordinate (eps x : ℂ) : ℂ := eps * x / (1 + eps * x)

noncomputable def radialCasimirJet (eps x d1 d2 : ℂ) : ℂ :=
  -eps * (x * (1 + eps * x) ^ 2 * d2 + (1 + eps * x) * (2 + eps * x) * d1)

noncomputable def gaussBandJet (t p1 p2 : ℂ) : ℂ := t * (1 - t) * p2 + (2 - 3 * t) * p1

theorem radialBandCoordinate_derivative (eps x : ℂ) (hx : 1 + eps * x ≠ 0) :
    HasDerivAt (radialBandCoordinate eps) (eps / (1 + eps * x) ^ 2) x := by
  have h := ((hasDerivAt_id x).const_mul eps).div
    (((hasDerivAt_id x).const_mul eps).const_add 1) hx
  convert h using 1
  dsimp [radialBandCoordinate]
  congr 1
  ring

theorem radialBandCoordinate_second_derivative {eps x : ℂ}
    (heps : eps = 1 ∨ eps = -1) (hx : 1 + eps * x ≠ 0) :
    HasDerivAt (fun z : ℂ => eps / (1 + eps * z) ^ 2)
      (-2 / (1 + eps * x) ^ 3) x := by
  have h := (hasDerivAt_const x eps).div
    ((((hasDerivAt_id x).const_mul eps).const_add 1).pow 2) (pow_ne_zero 2 hx)
  dsimp at h
  convert h using 1
  rcases heps with rfl | rfl <;> simp only [one_mul, neg_one_mul] at * <;>
    field_simp <;> ring

/-- Exact signed chain-rule substitution in the radial differential expression. -/
theorem radialCasimir_change_of_variable {eps x : ℂ} (heps : eps = 1 ∨ eps = -1)
    (hx : 1 + eps * x ≠ 0) (p1 p2 : ℂ) :
    radialCasimirJet eps x (eps / (1 + eps * x) ^ 2 * p1)
      (p2 / (1 + eps * x) ^ 4 - 2 * p1 / (1 + eps * x) ^ 3) =
      -gaussBandJet (radialBandCoordinate eps x) p1 p2 := by
  rcases heps with rfl | rfl <;>
    simp only [radialCasimirJet, gaussBandJet, radialBandCoordinate,
      one_mul, neg_one_mul] at * <;>
    field_simp <;> ring

/-- The Gauss differential equation supplies the local band eigenresponse.
This does not assert global square integrability or self-adjoint-domain admission. -/
theorem signed_radial_band_response {eps x ell p0 p1 p2 : ℂ}
    (heps : eps = 1 ∨ eps = -1) (hx : 1 + eps * x ≠ 0)
    (hband : gaussBandJet (radialBandCoordinate eps x) p1 p2 + ell * (ell + 2) * p0 = 0) :
    radialCasimirJet eps x (eps / (1 + eps * x) ^ 2 * p1)
      (p2 / (1 + eps * x) ^ 4 - 2 * p1 / (1 + eps * x) ^ 3) =
      ell * (ell + 2) * p0 := by
  rw [radialCasimir_change_of_variable heps hx]
  exact neg_eq_iff_add_eq_zero.mpr hband

theorem radial_band_label_matches_arithmetic (s : ℂ) :
    (2 * s - 2) * ((2 * s - 2) + 2) = casimir s := by
  dsimp [casimir]
  ring

/-- First compact/noncompact band, evaluated without an assumed Gauss equation. -/
theorem first_radial_band_response {eps x : ℂ} (heps : eps = 1 ∨ eps = -1)
    (hx : 1 + eps * x ≠ 0) :
    radialCasimirJet eps x (eps / (1 + eps * x) ^ 2 * (-3 / 2))
      (0 / (1 + eps * x) ^ 4 - 2 * (-3 / 2) / (1 + eps * x) ^ 3) =
      3 * (1 - 3 / 2 * radialBandCoordinate eps x) := by
  rw [radialCasimir_change_of_variable heps hx]
  dsimp [gaussBandJet]
  ring

section ArithmeticKernelIdentification

open CompactDualKernelRoot

/-- The existing arithmetic basis read in the existing kernel-derived response germs. -/
noncomputable def arithmeticKernelReadout : ArithmeticCore →ₗ[ℂ] PowerSeries ℂ :=
  Finsupp.linearCombination ℂ kernelRootGerm

theorem arithmeticKernelReadout_root (r : ArithmeticRoot) :
    arithmeticKernelReadout (rootVector r) = kernelRootGerm r := by
  simp [arithmeticKernelReadout, rootVector]

theorem arithmeticKernelReadout_normalized (r : ArithmeticRoot) :
    PowerSeries.coeff 0 (arithmeticKernelReadout (rootVector r)) = 1 := by
  rw [arithmeticKernelReadout_root]
  exact radialResponse_normalized r.val

theorem arithmeticKernelReadout_ne_zero (r : ArithmeticRoot) :
    arithmeticKernelReadout (rootVector r) ≠ 0 := by
  rw [arithmeticKernelReadout_root]
  exact (kernelRootGerm_calculation r).1

/-- The companion's actual differential expression, packaged as a linear map. -/
noncomputable def kernelResponseCasimir : PowerSeries ℂ →ₗ[ℂ] PowerSeries ℂ where
  toFun := bandCasimir
  map_add' f g := by
    ext n
    simp only [coeff_bandCasimir, map_add]
    ring
  map_smul' c f := by
    ext n
    simp only [coeff_bandCasimir, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- Uniqueness identifies any normalized solution with this same readout. -/
theorem arithmeticKernelReadout_unique (r : ArithmeticRoot) (f : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 f = 1)
    (hC : kernelResponseCasimir f = casimir r.val • f) :
    f = arithmeticKernelReadout (rootVector r) := by
  rw [arithmeticKernelReadout_root]
  exact radialResponse_unique r.val f h0 hC

noncomputable def arithmeticCasimir : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  Finsupp.linearCombination ℂ (fun r => casimir r.val • rootVector r)

theorem arithmeticCasimir_root (r : ArithmeticRoot) :
    arithmeticCasimir (rootVector r) = casimir r.val • rootVector r := by
  simp [arithmeticCasimir, rootVector]

/-- Exact Casimir intertwining on the whole finite arithmetic core, not just labels. -/
theorem arithmeticKernelReadout_intertwines :
    kernelResponseCasimir.comp arithmeticKernelReadout =
      arithmeticKernelReadout.comp arithmeticCasimir := by
  apply Finsupp.lhom_ext'
  intro r
  apply LinearMap.ext_ring
  change kernelResponseCasimir (arithmeticKernelReadout (rootVector r)) =
    arithmeticKernelReadout (arithmeticCasimir (rootVector r))
  rw [arithmeticCasimir_root, map_smul, arithmeticKernelReadout_root]
  exact (kernelRootGerm_calculation r).2.1

theorem arithmeticKernelReadout_scale_character (r : ArithmeticRoot) (t : ℝ) :
    arithmeticKernelReadout (rootScale t (rootVector r)) =
      Complex.exp ((r.val - 1 / 2) * (t : ℂ)) • kernelRootGerm r := by
  rw [rootScale_character, map_smul, arithmeticKernelReadout_root]

/-! First-order realization of the existing scale equation C = 4 D^2 - I.
The two entries are response and first scale derivative, in the original
formal-series representation. This is not an identification with D_u T_K. -/

abbrev KernelScaleJet := PowerSeries ℂ × PowerSeries ℂ

/-- The coefficient 1/4 and the identity term come from C = 4 D^2 - I.
No arithmetic parameter enters this generator. -/
noncomputable def kernelScaleGenerator : KernelScaleJet →ₗ[ℂ] KernelScaleJet :=
  (LinearMap.snd ℂ (PowerSeries ℂ) (PowerSeries ℂ)).prod
    ((1 / 4 : ℂ) • (kernelResponseCasimir + LinearMap.id).comp
      (LinearMap.fst ℂ (PowerSeries ℂ) (PowerSeries ℂ)))

theorem kernelScaleGenerator_apply (v : KernelScaleJet) :
    kernelScaleGenerator v = (v.2, (1 / 4 : ℂ) • (kernelResponseCasimir v.1 + v.1)) := rfl

theorem kernelScaleGenerator_square (v : KernelScaleJet) :
    (4 : ℂ) • kernelScaleGenerator (kernelScaleGenerator v) - v =
      (kernelResponseCasimir v.1, kernelResponseCasimir v.2) := by
  simp only [kernelScaleGenerator_apply, Prod.smul_mk, smul_smul]
  norm_num
  apply Prod.ext <;> simp

/-- The two scale rates are forced by the quadratic response, not selected
by the scalar radial germ, which is the same at s and 1-s. -/
theorem kernelScaleRate_iff (s a : ℂ) :
    4 * a ^ 2 - 1 = casimir s ↔ a = s - 1 / 2 ∨ a = -(s - 1 / 2) := by
  have hf : 4 * a ^ 2 - 1 - casimir s =
      4 * ((a - (s - 1 / 2)) * (a + (s - 1 / 2))) := by
    dsimp [casimir]
    ring
  rw [← sub_eq_zero, hf, mul_eq_zero]
  norm_num
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg, neg_sub]

/-- The original normalized response with the first-jet datum selecting the
s branch. Its first component remains the previously derived radial germ. -/
noncomputable def kernelScaleJet (s : ℂ) : KernelScaleJet :=
  (radialResponse s, (s - 1 / 2) • radialResponse s)

theorem kernelScaleJet_eigen (s : ℂ) :
    kernelScaleGenerator (kernelScaleJet s) = (s - 1 / 2) • kernelScaleJet s := by
  rw [kernelScaleGenerator_apply]
  apply Prod.ext
  · rfl
  · change (1 / 4 : ℂ) • (bandCasimir (radialResponse s) + radialResponse s) =
      (s - 1 / 2) • ((s - 1 / 2) • radialResponse s)
    rw [radialResponse_casimir]
    simp only [smul_add, smul_smul]
    ext n
    simp only [map_add, map_smul, smul_eq_mul, casimir]
    ring

/-- The normalized first-order equation identifies the full root response,
not merely its Casimir eigenvalue or its scalar component. -/
theorem kernelScaleJet_unique (s : ℂ) (v : KernelScaleJet)
    (h0 : PowerSeries.coeff 0 v.1 = 1)
    (hD : kernelScaleGenerator v = (s - 1 / 2) • v) :
    v = kernelScaleJet s := by
  have hg := congrArg Prod.fst hD
  change v.2 = (s - 1 / 2) • v.1 at hg
  have hh := congrArg Prod.snd hD
  change (1 / 4 : ℂ) • (kernelResponseCasimir v.1 + v.1) =
    (s - 1 / 2) • v.2 at hh
  rw [hg, smul_smul] at hh
  have hC : kernelResponseCasimir v.1 = casimir s • v.1 := by
    ext n
    have hn := congrArg (PowerSeries.coeff n) hh
    simp only [map_smul, map_add, smul_eq_mul] at hn ⊢
    dsimp [casimir]
    linear_combination 4 * hn
  have hf : v.1 = radialResponse s := radialResponse_unique s v.1 h0 hC
  apply Prod.ext
  · exact hf
  · change v.2 = (s - 1 / 2) • radialResponse s
    rw [hg, hf]

/-- Every successive scale response is generated by the same operator. -/
theorem kernelScaleJet_recursive_response (s : ℂ) (n : ℕ) :
    (kernelScaleGenerator : KernelScaleJet → KernelScaleJet)^[n] (kernelScaleJet s) =
      (s - 1 / 2) ^ n • kernelScaleJet s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, kernelScaleJet_eigen,
      smul_smul, pow_succ]

/-- Keeping the first derivative distinguishes the reciprocal labels that
the scalar radial response alone identifies. -/
theorem kernelScaleJet_eq_iff (s q : ℂ) : kernelScaleJet s = kernelScaleJet q ↔ s = q := by
  constructor
  · intro h
    have h0 := congrArg (fun v : KernelScaleJet => PowerSeries.coeff 0 v.2) h
    simpa [kernelScaleJet, radialResponse_normalized] using h0
  · rintro rfl
    rfl

private theorem scalarScaleODE_unique (a : ℂ) (f : ℝ → ℂ)
    (hf : ∀ t, HasDerivAt f (a * f t) t) (t : ℝ) :
    f t = Complex.exp (a * (t : ℂ)) * f 0 := by
  let g : ℝ → ℂ := fun u => Complex.exp (-a * (u : ℂ)) * f u
  have hg : ∀ u, HasDerivAt g 0 u := by
    intro u
    have hl : HasDerivAt (fun v : ℝ => -a * (v : ℂ)) (-a) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-a)
    convert hl.cexp.mul (hf u) using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt)
    (fun u => (hg u).deriv) t 0
  apply mul_left_cancel₀ (Complex.exp_ne_zero (-a * (t : ℂ)))
  calc
    _ = f 0 := by simpa [g] using hc
    _ = _ := by rw [← mul_assoc, ← Complex.exp_add]; simp [neg_mul]

/-- Solve the two-component band equation by an integrating factor. The
first-jet initial datum selects the s branch of the two quadratic rates. -/
theorem kernelScaleBand_unique (s : ℂ) (f g : ℝ → ℂ)
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (((casimir s + 1) / 4) * f t) t)
    (hinit : g 0 = (s - 1 / 2) * f 0) (t : ℝ) :
    f t = Complex.exp ((s - 1 / 2) * (t : ℂ)) * f 0 ∧
      g t = (s - 1 / 2) * f t := by
  have hh : ∀ u, HasDerivAt (fun v => g v - (s - 1 / 2) * f v)
      (-(s - 1 / 2) * (g u - (s - 1 / 2) * f u)) u := by
    intro u
    convert (hg u).sub ((hf u).const_mul (s - 1 / 2)) using 1
    dsimp [casimir]
    ring
  have hzero (u : ℝ) : g u - (s - 1 / 2) * f u = 0 := by
    rw [scalarScaleODE_unique (-(s - 1 / 2)) _ hh u, hinit, sub_self, mul_zero]
  have hfirst : ∀ u, HasDerivAt f ((s - 1 / 2) * f u) u := by
    intro u
    have h := hf u
    rw [sub_eq_zero.mp (hzero u)] at h
    exact h
  exact ⟨scalarScaleODE_unique (s - 1 / 2) f hfirst t, sub_eq_zero.mp (hzero t)⟩

/-- Exponential solution of the derived first-order equation on its s branch.
The arithmetic rootScale map is not used to define this solution. -/
noncomputable def kernelScaleOrbit (s : ℂ) (t : ℝ) : KernelScaleJet :=
  Complex.exp ((s - 1 / 2) * (t : ℂ)) • kernelScaleJet s

theorem kernelScaleOrbit_zero (s : ℂ) : kernelScaleOrbit s 0 = kernelScaleJet s := by
  simp [kernelScaleOrbit]

/-- The ODE is checked at every formal coefficient, without claiming a
normed completion or global operator domain for the power-series space. -/
theorem kernelScaleOrbit_coefficient_ode (s : ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ =>
      (PowerSeries.coeff n (kernelScaleOrbit s u).1,
        PowerSeries.coeff n (kernelScaleOrbit s u).2))
      (PowerSeries.coeff n (kernelScaleGenerator (kernelScaleOrbit s t)).1,
        PowerSeries.coeff n (kernelScaleGenerator (kernelScaleOrbit s t)).2) t := by
  have hl : HasDerivAt (fun u : ℝ => (s - 1 / 2) * (u : ℂ)) (s - 1 / 2) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (s - 1 / 2)
  have he := hl.cexp
  have hd := (he.mul_const (PowerSeries.coeff n (kernelScaleJet s).1)).prodMk
    (he.mul_const (PowerSeries.coeff n (kernelScaleJet s).2))
  simpa [kernelScaleOrbit, map_smul, kernelScaleJet_eigen, smul_smul, mul_assoc] using hd

/-- Direct response-jet readout, retaining the original scalar readout as
its first component. It adds no root admission or covariance field. -/
noncomputable def arithmeticKernelJetReadout : ArithmeticCore →ₗ[ℂ] KernelScaleJet :=
  Finsupp.linearCombination ℂ (fun r => kernelScaleJet r.val)

theorem arithmeticKernelJetReadout_root (r : ArithmeticRoot) :
    arithmeticKernelJetReadout (rootVector r) = kernelScaleJet r.val := by
  simp [arithmeticKernelJetReadout, rootVector]

/-- A normalized response with the arithmetic scale character is exactly the
existing arithmetic root readout. No separate readout-equality premise is needed. -/
theorem arithmeticKernelJetReadout_root_iff (r : ArithmeticRoot) (v : KernelScaleJet) :
    v = arithmeticKernelJetReadout (rootVector r) ↔
      PowerSeries.coeff 0 v.1 = 1 ∧
        kernelScaleGenerator v = (r.val - 1 / 2) • v := by
  rw [arithmeticKernelJetReadout_root]
  constructor
  · rintro rfl
    exact ⟨radialResponse_normalized r.val, kernelScaleJet_eigen r.val⟩
  · rintro ⟨h0, hD⟩
    exact kernelScaleJet_unique r.val v h0 hD

theorem arithmeticKernelJetReadout_fst :
    (LinearMap.fst ℂ (PowerSeries ℂ) (PowerSeries ℂ)).comp arithmeticKernelJetReadout =
      arithmeticKernelReadout := by
  apply Finsupp.lhom_ext'
  intro r
  apply LinearMap.ext_ring
  change (arithmeticKernelJetReadout (rootVector r)).1 = arithmeticKernelReadout (rootVector r)
  rw [arithmeticKernelJetReadout_root, arithmeticKernelReadout_root]
  rfl

/-- Distinct first-order eigenvalues make the response-jet readout faithful
on the finite arithmetic core. No norm or positivity premise is involved. -/
theorem arithmeticKernelJetReadout_injective : Function.Injective arithmeticKernelJetReadout := by
  change LinearIndependent ℂ (fun r : ArithmeticRoot => kernelScaleJet r.val)
  refine Module.End.eigenvectors_linearIndependent' kernelScaleGenerator
    (fun r : ArithmeticRoot => r.val - 1 / 2) ?_ (fun r => kernelScaleJet r.val) ?_
  · intro r q h
    apply Subtype.ext
    simpa using h
  · intro r
    refine ⟨Module.End.mem_eigenspace_iff.mpr (kernelScaleJet_eigen r.val), ?_⟩
    intro h
    exact radialResponse_ne_zero r.val (congrArg Prod.fst h)

noncomputable def arithmeticScaleGenerator : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  Finsupp.linearCombination ℂ (fun r => (r.val - 1 / 2) • rootVector r)

theorem arithmeticScaleGenerator_root (r : ArithmeticRoot) :
    arithmeticScaleGenerator (rootVector r) = (r.val - 1 / 2) • rootVector r := by
  simp [arithmeticScaleGenerator, rootVector]

theorem arithmeticKernelJetReadout_intertwines :
    kernelScaleGenerator.comp arithmeticKernelJetReadout =
      arithmeticKernelJetReadout.comp arithmeticScaleGenerator := by
  apply Finsupp.lhom_ext'
  intro r
  apply LinearMap.ext_ring
  change kernelScaleGenerator (arithmeticKernelJetReadout (rootVector r)) =
    arithmeticKernelJetReadout (arithmeticScaleGenerator (rootVector r))
  rw [arithmeticScaleGenerator_root, map_smul]
  exact ((arithmeticKernelJetReadout_root_iff r _).mp rfl).2

/-- The response generator restricted to the packet space it already preserves. -/
noncomputable def kernelPacketGenerator :
    LinearMap.range arithmeticKernelJetReadout →ₗ[ℂ]
      LinearMap.range arithmeticKernelJetReadout :=
  kernelScaleGenerator.restrict (by
    rintro v ⟨u, rfl⟩
    exact ⟨arithmeticScaleGenerator u,
      (LinearMap.congr_fun arithmeticKernelJetReadout_intertwines u).symm⟩)

theorem kernelPacketGenerator_coe (v : LinearMap.range arithmeticKernelJetReadout) :
    (kernelPacketGenerator v : KernelScaleJet) = kernelScaleGenerator v := rfl

/-- Packet coordinates and their actual response jets, with no completion or
additional action-admission field. -/
noncomputable def arithmeticKernelJetEquiv :
    ArithmeticCore ≃ₗ[ℂ] LinearMap.range arithmeticKernelJetReadout :=
  LinearEquiv.ofInjective arithmeticKernelJetReadout arithmeticKernelJetReadout_injective

/-- The explicit arithmetic generator is exactly the restricted response
generator in packet coordinates. No action-equality hypothesis is needed. -/
theorem arithmeticScaleGenerator_eq_kernel_restriction :
    arithmeticScaleGenerator = arithmeticKernelJetEquiv.symm.toLinearMap.comp
      (kernelPacketGenerator.comp arithmeticKernelJetEquiv.toLinearMap) := by
  apply LinearMap.ext
  intro u
  apply arithmeticKernelJetEquiv.injective
  change arithmeticKernelJetEquiv (arithmeticScaleGenerator u) =
    arithmeticKernelJetEquiv
      (arithmeticKernelJetEquiv.symm (kernelPacketGenerator (arithmeticKernelJetEquiv u)))
  rw [arithmeticKernelJetEquiv.apply_symm_apply]
  apply Subtype.ext
  exact (LinearMap.congr_fun arithmeticKernelJetReadout_intertwines u).symm

/-- Faithfulness leaves no second packet generator with the same readout. -/
theorem arithmeticScaleGenerator_unique (A : ArithmeticCore →ₗ[ℂ] ArithmeticCore)
    (h : kernelScaleGenerator.comp arithmeticKernelJetReadout =
      arithmeticKernelJetReadout.comp A) : A = arithmeticScaleGenerator := by
  apply LinearMap.ext
  intro u
  apply arithmeticKernelJetReadout_injective
  exact (LinearMap.congr_fun h u).symm.trans
    (LinearMap.congr_fun arithmeticKernelJetReadout_intertwines u)

/-- The one-step identification propagates through the entire finite response
recursion on the arithmetic core, with no further admission hypotheses. -/
theorem arithmeticKernelJetReadout_recursive_response (n : ℕ) (u : ArithmeticCore) :
    (kernelScaleGenerator : KernelScaleJet → KernelScaleJet)^[n]
        (arithmeticKernelJetReadout u) =
      arithmeticKernelJetReadout
        ((arithmeticScaleGenerator : ArithmeticCore → ArithmeticCore)^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact LinearMap.congr_fun arithmeticKernelJetReadout_intertwines _

/-- Compare the derived exponential solution with the already constructed
arithmetic action only after checking its differential equation. -/
theorem arithmeticKernelJetReadout_scale (r : ArithmeticRoot) (t : ℝ) :
    arithmeticKernelJetReadout (rootScale t (rootVector r)) = kernelScaleOrbit r.val t := by
  rw [rootScale_character, map_smul, arithmeticKernelJetReadout_root]
  rfl

/-- The entire finite-packet action is the linear extension of the derived
kernel-response orbits, not a coordinate pullback of the two-point kernel. -/
theorem arithmeticKernelJetReadout_scale_action (t : ℝ) :
    arithmeticKernelJetReadout.comp (rootScale t) =
      Finsupp.linearCombination ℂ (fun r : ArithmeticRoot => kernelScaleOrbit r.val t) := by
  apply Finsupp.lhom_ext'
  intro r
  apply LinearMap.ext_ring
  simpa [rootVector] using arithmeticKernelJetReadout_scale r t

end ArithmeticKernelIdentification

section FinitePackets

open scoped InnerProductSpace

variable {I : Type*}

/-- A packet of actual vectors generates the Hermitian matrix, without an
independent Hermitian-matrix premise. Lean's inner product is linear on the right. -/
theorem finite_gram_packet_isHermitian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (packet : I → E) :
    Matrix.IsHermitian (fun i j => ⟪packet i, packet j⟫_ℂ) := by
  ext i j
  exact inner_conj_symm (packet i) (packet j)

variable [Fintype I] [DecidableEq I]

/-- The actual matrix action, in the standard positive Euclidean inner product. -/
theorem finite_packet_hermitian {A : Matrix I I ℂ} (hA : A.IsHermitian)
    (v w : EuclideanSpace ℂ I) :
    ⟪A.toEuclideanLin v, w⟫_ℂ = ⟪v, A.toEuclideanLin w⟫_ℂ :=
  (Matrix.isHermitian_iff_isSymmetric.mp hA) v w

theorem finite_packet_diagonal_real {A : Matrix I I ℂ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℂ I) : (⟪v, A.toEuclideanLin v⟫_ℂ).im = 0 :=
  (Matrix.isHermitian_iff_isSymmetric.mp hA).im_inner_self_apply v

/-- Only the identified diagonal is needed; an orthogonal response remainder is allowed. -/
theorem finite_packet_response_real {A : Matrix I I ℂ} (hA : A.IsHermitian)
    {v : EuclideanSpace ℂ I} (hv : v ≠ 0) {lam : ℂ}
    (hresponse : ⟪v, A.toEuclideanLin v - lam • v⟫_ℂ = 0) : lam.im = 0 := by
  have hdiag : ⟪v, A.toEuclideanLin v⟫_ℂ = lam * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at hresponse
    simpa only [Complex.ofReal_pow] using sub_eq_zero.mp hresponse
  have hi := finite_packet_diagonal_real hA v
  rw [hdiag] at hi
  have hprod : lam.im * ‖v‖ ^ 2 = 0 := by
    simpa only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, zero_add, add_zero] using hi
  exact (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))

/-- Connect the finite native packet result to the existing arithmetic Casimir.
The matrix/root diagonal identification is an explicit input, not a consequence
of assigning labels to a Gram matrix. -/
theorem finite_packet_response_forces_line {A : Matrix I I ℂ} (hA : A.IsHermitian)
    {v : EuclideanSpace ℂ I} (hv : v ≠ 0) {s : ℂ} (hs : s.im ≠ 0)
    (hresponse : ⟪v, A.toEuclideanLin v - casimir s • v⟫_ℂ = 0) : s.re = 1 / 2 := by
  have h := finite_packet_response_real hA hv hresponse
  rw [casimir_im] at h
  have := (mul_eq_zero.mp h).resolve_right hs
  linarith

end FinitePackets

end CompactDualSpectrum

#print axioms CompactDualSpectrum.denominatorResidual_formula
#print axioms CompactDualSpectrum.denominatorResidual_all_iff
#print axioms CompactDualSpectrum.denominatorResidual_one_iff_spectral_compatibility
#print axioms CompactDualSpectrum.riemannHypothesis_of_denominator_residual
#print axioms CompactDualSpectrum.denominator_residual_at_zeta_roots_iff_RH
#print axioms CompactDualSpectrum.radialBandCoordinate_derivative
#print axioms CompactDualSpectrum.radialBandCoordinate_second_derivative
#print axioms CompactDualSpectrum.radialCasimir_change_of_variable
#print axioms CompactDualSpectrum.signed_radial_band_response
#print axioms CompactDualSpectrum.radial_band_label_matches_arithmetic
#print axioms CompactDualSpectrum.first_radial_band_response
#print axioms CompactDualSpectrum.arithmeticKernelReadout_root
#print axioms CompactDualSpectrum.arithmeticKernelReadout_normalized
#print axioms CompactDualSpectrum.arithmeticKernelReadout_ne_zero
#print axioms CompactDualSpectrum.arithmeticKernelReadout_unique
#print axioms CompactDualSpectrum.arithmeticKernelReadout_intertwines
#print axioms CompactDualSpectrum.arithmeticKernelReadout_scale_character
#print axioms CompactDualSpectrum.kernelScaleGenerator_square
#print axioms CompactDualSpectrum.kernelScaleRate_iff
#print axioms CompactDualSpectrum.kernelScaleJet_eigen
#print axioms CompactDualSpectrum.kernelScaleJet_unique
#print axioms CompactDualSpectrum.kernelScaleJet_recursive_response
#print axioms CompactDualSpectrum.kernelScaleJet_eq_iff
#print axioms CompactDualSpectrum.kernelScaleBand_unique
#print axioms CompactDualSpectrum.kernelScaleOrbit_zero
#print axioms CompactDualSpectrum.kernelScaleOrbit_coefficient_ode
#print axioms CompactDualSpectrum.arithmeticKernelJetReadout_intertwines
#print axioms CompactDualSpectrum.kernelPacketGenerator_coe
#print axioms CompactDualSpectrum.arithmeticScaleGenerator_eq_kernel_restriction
#print axioms CompactDualSpectrum.arithmeticScaleGenerator_unique
#print axioms CompactDualSpectrum.arithmeticKernelJetReadout_root_iff
#print axioms CompactDualSpectrum.arithmeticKernelJetReadout_recursive_response
#print axioms CompactDualSpectrum.arithmeticKernelJetReadout_fst
#print axioms CompactDualSpectrum.arithmeticKernelJetReadout_injective
#print axioms CompactDualSpectrum.arithmeticKernelJetReadout_scale
#print axioms CompactDualSpectrum.arithmeticKernelJetReadout_scale_action
#print axioms CompactDualSpectrum.finite_packet_hermitian
#print axioms CompactDualSpectrum.finite_gram_packet_isHermitian
#print axioms CompactDualSpectrum.finite_packet_response_forces_line
