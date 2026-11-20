import Drk.Papers.NoFreeParameters.QuaternionicWeightedCubicAudit
import Mathlib.Tactic.NoncommRing

/-!
Full compact quaternionic recentering for the SAME pairing `1 + q * star r`.
The convention is a left projective row `(1,q)` acted on the RIGHT by a
quaternionic-unitary matrix. It must not be silently replaced by a right
projective column convention, whose full-valued Hermitian pairing has the
opposite scalar order.

The calculated degree-three value multiplier is `rho3(d) = normSq d • d`.
With this exact multiplier, the whole origin row `K(0,r)=1` determines the full kernel,
not just its diagonal. This row condition is stronger than `K(0,0)=1` and
is not inserted by a free gauge change. Continuity covers the orthogonal pairs where the
recentring chart denominator vanishes. Its full-valued reproducing-measure
obstruction is then inherited by an initially unspecified kernel. The value
multiplier itself remains an explicit candidate identification; a cubic
kernel diagonal alone does not determine its quaternionic phase action.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicCompactRecentring

open Quaternion MeasureTheory
open Filter Topology
open QuaternionicWeightedCubicAudit (kernel)
open QuaternionicPhaseEmbedding (complexScalar)

-- Review role: SUPPORT | QuaternionicCompactRecentring.radial
def radial (a : ℍ) : ℝ := 1 + normSq a

-- Review role: SUPPORT | QuaternionicCompactRecentring.raw
def raw (a : ℍ) (v : Fin 2 → ℍ) : Fin 2 → ℍ :=
  ![v 0 + v 1 * star a, v 1 - v 0 * a]

-- Review role: SUPPORT | QuaternionicCompactRecentring.homogeneous
def homogeneous (a : ℍ) (v : Fin 2 → ℍ) : Fin 2 → ℍ :=
  (Real.sqrt (radial a))⁻¹ • raw a v

-- Review role: SUPPORT | QuaternionicCompactRecentring.denominator
def denominator (a q : ℍ) : ℍ := 1 + q * star a

-- Review role: SUPPORT | QuaternionicCompactRecentring.recentre
def recentre (a q : ℍ) : ℍ := (denominator a q)⁻¹ * (q - a)

-- Review role: SUPPORT | QuaternionicCompactRecentring.rho3
def rho3 (d : ℍ) : ℍ := normSq d • d

/-- The radial/imaginary weight split is the derivative of the calculated
value multiplier itself. It does not count imaginary dimensions: the extra
term comes from differentiating the squared norm. -/
-- Review role: MAIN | QuaternionicCompactRecentring.rho3_derivative_at_one
theorem rho3_derivative_at_one (h : ℍ) :
    HasDerivAt (fun t : ℝ => rho3 (1 + t • h))
      (h + ((2 * h.re : ℝ) : ℍ)) 0 := by
  simpa [rho3, QuaternionicWeightedCubicAudit.kernel] using
    QuaternionicWeightedCubicAudit.first_label_derivative h 1 1

private theorem radial_pos (a : ℍ) : 0 < radial a := by
  have h := Quaternion.normSq_nonneg (a := a)
  dsimp [radial]
  linarith

private theorem raw_gram (a : ℍ) (v w : Fin 2 → ℍ) :
    raw a v 0 * star (raw a w 0) + raw a v 1 * star (raw a w 1) =
      radial a • (v 0 * star (w 0) + v 1 * star (w 1)) := by
  ext <;> simp [raw, radial, Quaternion.normSq_def'] <;> ring

/-- The normalized homogeneous matrix preserves the FULL quaternionic row
pairing, including all three imaginary coordinates. -/
-- Review role: MAIN | QuaternionicCompactRecentring.homogeneous_gram
theorem homogeneous_gram (a : ℍ) (v w : Fin 2 → ℍ) :
    homogeneous a v 0 * star (homogeneous a w 0) +
      homogeneous a v 1 * star (homogeneous a w 1) =
        v 0 * star (w 0) + v 1 * star (w 1) := by
  have hs : (Real.sqrt (radial a))⁻¹ * (Real.sqrt (radial a))⁻¹ * radial a = 1 := by
    have hh := Real.mul_self_sqrt (le_of_lt (radial_pos a))
    have hn : Real.sqrt (radial a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (radial_pos a))
    field_simp
    nlinarith
  simp only [homogeneous, Pi.smul_apply, Quaternion.star_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add]
  rw [raw_gram, smul_smul, hs, one_smul]

/-- Right matrix multiplication is left quaternionic linear. -/
-- Review role: BRIDGE | QuaternionicCompactRecentring.raw_left_linear
theorem raw_left_linear (a c : ℍ) (v : Fin 2 → ℍ) :
    raw a (fun i => c * v i) = fun i => c * raw a v i := by
  funext i
  fin_cases i <;> simp [raw, mul_add, mul_sub, mul_assoc]

private theorem denominator_self (a : ℍ) : denominator a a = (radial a : ℍ) := by
  simp [denominator, radial, self_mul_star]

private theorem denominator_self_ne_zero (a : ℍ) : denominator a a ≠ 0 := by
  rw [denominator_self]
  intro h
  have hr := congrArg (fun q : ℍ => q.re) h
  exact (ne_of_gt (radial_pos a)) hr

-- Review role: BRIDGE | QuaternionicCompactRecentring.recentre_self
theorem recentre_self (a : ℍ) : recentre a a = 0 := by simp [recentre]

/-- Restoring the denominator gives the literal homogeneous row. -/
-- Review role: BRIDGE | QuaternionicCompactRecentring.raw_affine
theorem raw_affine (a q : ℍ) (hq : denominator a q ≠ 0) :
    raw a ![1, q] = fun i => denominator a q * (![1, recentre a q] : Fin 2 → ℍ) i := by
  funext i
  fin_cases i
  · simp [raw, denominator]
  · simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, recentre]
    change q - a = denominator a q * ((denominator a q)⁻¹ * (q - a))
    rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]

/-- The unnormalized denominator law avoids commuting any quaternionic
factors. Its real radial normalization is precisely the homogeneous one. -/
-- Review role: MAIN | QuaternionicCompactRecentring.pair_recentring
theorem pair_recentring (a q r : ℍ)
    (hq : denominator a q ≠ 0) (hr : denominator a r ≠ 0) :
    denominator a q * (1 + recentre a q * star (recentre a r)) *
        star (denominator a r) = radial a • (1 + q * star r) := by
  have h := raw_gram a ![1, q] ![1, r]
  rw [raw_affine a q hq, raw_affine a r hr] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, star_one,
    star_mul] at h
  convert h using 1
  noncomm_ring

private theorem rho3_mul (x y : ℍ) : rho3 (x * y) = rho3 x * rho3 y := by
  simp only [rho3, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm]

private theorem rho3_star (x : ℍ) : rho3 (star x) = star (rho3 x) := by
  simp [rho3, Quaternion.star_smul, normSq_star]

private theorem rho3_real_smul (c : ℝ) (x : ℍ) :
    rho3 (c • x) = c ^ 3 • rho3 x := by
  simp only [rho3, normSq_smul, smul_smul]
  congr 1
  ring

/-- The full weighted compact transport of the same kernel, with actual
recentring and correctly ordered endpoint multipliers. -/
-- Review role: MAIN | QuaternionicCompactRecentring.kernel_recentring
theorem kernel_recentring (a q r : ℍ)
    (hq : denominator a q ≠ 0) (hr : denominator a r ≠ 0) :
    rho3 (denominator a q) * kernel (recentre a q) (recentre a r) *
        star (rho3 (denominator a r)) = radial a ^ 3 • kernel q r := by
  have h := congrArg rho3 (pair_recentring a q r hq hr)
  rw [rho3_mul, rho3_mul, rho3_star, rho3_real_smul] at h
  exact h

private theorem rho3_denominator_self (a : ℍ) :
    rho3 (denominator a a) = ((radial a ^ 3 : ℝ) : ℍ) := by
  rw [denominator_self]
  simp only [rho3, normSq_coe, Quaternion.smul_coe]
  congr 1

private theorem star_rho3_denominator (a r : ℍ) :
    star (rho3 (denominator a r)) = kernel a r := by
  rw [← rho3_star]
  simp only [denominator, star_add, star_one, star_mul, star_star]
  rfl

/-- Origin normalization and the calculated compact value transport force
the kernel on every pair covered by the recentering chart. -/
-- Review role: MAIN | QuaternionicCompactRecentring.kernel_eq_of_recentring_chart
theorem kernel_eq_of_recentring_chart (K : ℍ → ℍ → ℍ)
    (hzero : ∀ r, K 0 r = 1)
    (htransport : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
          star (rho3 (denominator a r)) = radial a ^ 3 • K q r)
    (q r : ℍ) (hr : denominator q r ≠ 0) : K q r = kernel q r := by
  have h := htransport q q r (denominator_self_ne_zero q) hr
  rw [recentre_self, hzero, mul_one, star_rho3_denominator,
    rho3_denominator_self, Quaternion.coe_mul_eq_smul] at h
  exact (smul_right_injective ℍ (pow_ne_zero 3 (ne_of_gt (radial_pos q))) h).symm

/-- Evaluation against the origin section has zero first variation, even
along an arbitrary label path. The nonzero shared-slice probe keeps its
second label at `1/2`; it cannot be replaced by the origin section. -/
-- Review role: MAIN | QuaternionicCompactRecentring.origin_column_derivative_of_recentring
theorem origin_column_derivative_of_recentring (K : ℍ → ℍ → ℍ)
    (hzero : ∀ r, K 0 r = 1)
    (htransport : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
          star (rho3 (denominator a r)) = radial a ^ 3 • K q r)
    (path : ℝ → ℍ) (t₀ : ℝ) :
    HasDerivAt (fun t => K (path t) 0) 0 t₀ := by
  convert hasDerivAt_const t₀ (1 : ℍ) using 1
  funext t
  rw [kernel_eq_of_recentring_chart K hzero htransport (path t) 0
    (by simp [denominator])]
  simp [QuaternionicWeightedCubicAudit.kernel]

/-- Every imaginary/real ray pair lies in the recentering chart: its
denominator has real part one. Thus this whole slice is forced without
assuming continuity of the initially unspecified kernel. -/
-- Review role: BRIDGE | QuaternionicCompactRecentring.kernel_on_imaginary_real_rays
theorem kernel_on_imaginary_real_rays (K : ℍ → ℍ → ℍ)
    (hzero : ∀ r, K 0 r = 1)
    (htransport : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
          star (rho3 (denominator a r)) = radial a ^ 3 • K q r)
    (s t : ℝ) :
    K (s • QuaternionicGeneratorContraction.iUnit) (t • (1 : ℍ)) =
      kernel (s • QuaternionicGeneratorContraction.iUnit) (t • (1 : ℍ)) := by
  apply kernel_eq_of_recentring_chart K hzero htransport
  intro h
  have hre := congrArg (fun q : ℍ => q.re) h
  norm_num [denominator, QuaternionicGeneratorContraction.iUnit] at hre

/-- Near the origin in the second label, the denominator is nonzero in every
direction. Exact recentering therefore forces this derivative of the same
unknown kernel; no regularity hypothesis on that kernel is needed. -/
-- Review role: BRIDGE | QuaternionicCompactRecentring.first_label_derivative_of_recentring
theorem first_label_derivative_of_recentring (K : ℍ → ℍ → ℍ)
    (hzero : ∀ r, K 0 r = 1)
    (htransport : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
          star (rho3 (denominator a r)) = radial a ^ 3 • K q r)
    (u v : ℍ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => K (s • u) (t • v))
      (s • (u * star v + ((2 * (u * star v).re : ℝ) : ℍ))) 0 := by
  have hc : ContinuousAt (fun t : ℝ => denominator (s • u) (t • v)) 0 := by
    exact (continuous_const.add
      ((continuous_id.smul continuous_const).mul continuous_const)).continuousAt
  have hn : ∀ᶠ t : ℝ in 𝓝 0, denominator (s • u) (t • v) ≠ 0 :=
    hc.eventually_ne (by simp [denominator])
  have he : (fun t : ℝ => K (s • u) (t • v)) =ᶠ[𝓝 0]
      (fun t : ℝ => kernel (s • u) (t • v)) := by
    filter_upwards [hn] with t ht
    exact kernel_eq_of_recentring_chart K hzero htransport _ _ ht
  exact (QuaternionicWeightedCubicAudit.first_label_derivative u v s).congr_of_eventuallyEq he

/-- The complete mixed response is forced locally by the normalized origin
row and the specified quaternionic value transport. Its real component has
coefficient three and its imaginary components have coefficient one. -/
-- Review role: MAIN | QuaternionicCompactRecentring.mixed_jet_of_recentring
theorem mixed_jet_of_recentring (K : ℍ → ℍ → ℍ)
    (hzero : ∀ r, K 0 r = 1)
    (htransport : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
          star (rho3 (denominator a r)) = radial a ^ 3 • K q r)
    (u v : ℍ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => K (s • u) (t • v)) 0)
      (u * star v + ((2 * (u * star v).re : ℝ) : ℍ)) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).smul_const
    (u * star v + ((2 * (u * star v).re : ℝ) : ℍ))
  convert h using 1
  · funext s
    exact (first_label_derivative_of_recentring K hzero htransport u v s).deriv
  · simp

/-- The same unknown kernel cannot have a complex-differentiable shared slice
at the origin. Local recentering identifies that slice before differentiation;
neither continuity of `K` nor a separately prescribed complex-cubic value is
assumed. Necessity of the specified value cocycle for all candidates remains
a separate construction obligation. -/
-- Review role: MAIN | QuaternionicCompactRecentring.not_differentiableAt_complexSlice_of_recentring
theorem not_differentiableAt_complexSlice_of_recentring (K : ℍ → ℍ → ℍ)
    (hzero : ∀ r, K 0 r = 1)
    (htransport : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
          star (rho3 (denominator a r)) = radial a ^ 3 • K q r) :
    ¬ DifferentiableAt ℂ (QuaternionicWeightedCubicAudit.complexSlice K) 0 := by
  have hc : ContinuousAt (fun z : ℂ => 1 + z.re / 2) 0 := by fun_prop
  have hn : ∀ᶠ z : ℂ in 𝓝 0, 1 + z.re / 2 ≠ 0 :=
    hc.eventually_ne (by norm_num)
  have hh : complexScalar (1 / 2) = (⟨1 / 2, 0, 0, 0⟩ : ℍ) := by
    change (⟨(1 / 2 : ℂ).re, (1 / 2 : ℂ).im, 0, 0⟩ : ℍ) = _
    apply Quaternion.ext <;> norm_num
  have he : QuaternionicWeightedCubicAudit.complexSlice K =ᶠ[𝓝 0]
      QuaternionicWeightedCubicAudit.complexSlice QuaternionicWeightedCubicAudit.kernel := by
    filter_upwards [hn] with z hz
    have hden : denominator (complexScalar z) (complexScalar (1 / 2)) ≠ 0 := by
      intro hzero
      apply hz
      have h := congrArg (fun q : ℍ => q.re) hzero
      rw [hh] at h
      norm_num [denominator, complexScalar] at h
      linarith
    unfold QuaternionicWeightedCubicAudit.complexSlice
    rw [kernel_eq_of_recentring_chart K hzero htransport _ _ hden]
  intro hd
  exact QuaternionicWeightedCubicAudit.not_differentiableAt_complexSlice
    (he.differentiableAt_iff.mp hd)

private theorem kernel_continuous (q : ℍ) : Continuous (kernel q) := by
  unfold kernel
  exact (Quaternion.continuous_normSq.comp
    (continuous_const.add (continuous_const.mul continuous_star))).smul
      (continuous_const.add (continuous_const.mul continuous_star))

/-- Continuity supplies only the missing orthogonal-pair values. No scalar
phase, complex chart, or polynomial ansatz is supplied for `K`. The precise
quaternionic value cocycle remains an explicit hypothesis. -/
-- Review role: MAIN | QuaternionicCompactRecentring.kernel_eq_of_recentring
theorem kernel_eq_of_recentring (K : ℍ → ℍ → ℍ)
    (hcontinuous : ∀ q, Continuous (K q))
    (hzero : ∀ r, K 0 r = 1)
    (htransport : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
          star (rho3 (denominator a r)) = radial a ^ 3 • K q r) : K = kernel := by
  funext q r
  by_cases hr : denominator q r ≠ 0
  · exact kernel_eq_of_recentring_chart K hzero htransport q r hr
  · have hden : denominator q r = 0 := not_ne_iff.mp hr
    have hprod : r * star q = -1 := by
      unfold denominator at hden
      exact eq_neg_of_add_eq_zero_right hden
    have hpath (t : ℝ) : denominator q ((1 - t) • r) = ((t : ℝ) : ℍ) := by
      simp only [denominator, smul_mul_assoc, hprod, smul_neg]
      ext <;> (simp; try ring)
    have hc : Continuous (fun t : ℝ => (1 - t) • r) :=
      (continuous_const.sub continuous_id).smul continuous_const
    have heq : (fun t : ℝ => K q ((1 - t) • r)) =
        (fun t : ℝ => kernel q ((1 - t) • r)) := by
      apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
        ((hcontinuous q).comp hc) ((kernel_continuous q).comp hc)
      intro t ht
      apply kernel_eq_of_recentring_chart K hzero htransport
      rw [hpath]
      have ht0 : t ≠ 0 := by simpa using ht
      intro hh
      exact ht0 (by simpa using congrArg (fun q : ℍ => q.re) hh)
    have h := congrFun heq 0
    simpa using h

/-- An unspecified kernel with that actual compact value law and normalized
origin cannot simultaneously satisfy the positive reproducing integral. -/
-- Review role: MAIN | QuaternionicCompactRecentring.no_reproducing_kernel
theorem no_reproducing_kernel (K : ℍ → ℍ → ℍ)
    (hcontinuous : ∀ q, Continuous (K q))
    (hzero : ∀ r, K 0 r = 1)
    (htransport : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
          star (rho3 (denominator a r)) = radial a ^ 3 • K q r)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (hInt : ∀ a b : Fin 3,
      Integrable (fun x => K (QuaternionicCubicMeasureObstruction.probe a) (label x) *
        K (label x) (QuaternionicCubicMeasureObstruction.probe b)) μ)
    (hrep : ∀ a b : Fin 3,
      (∫ x, K (QuaternionicCubicMeasureObstruction.probe a) (label x) *
        K (label x) (QuaternionicCubicMeasureObstruction.probe b) ∂μ) =
          K (QuaternionicCubicMeasureObstruction.probe a)
            (QuaternionicCubicMeasureObstruction.probe b)) : False := by
  have hK := kernel_eq_of_recentring K hcontinuous hzero htransport
  subst K
  exact QuaternionicWeightedCubicAudit.no_positive_reproducing_measure μ label hInt hrep

end Drk.FPL.QuaternionicCompactRecentring
