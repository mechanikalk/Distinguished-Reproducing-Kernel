import Concise.CompactProjectionOptimality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Constructed compact angular quotient metric. No identification with a Riemannian
Fubini–Study metric or its geodesic path lengths is assumed or claimed. -/
noncomputable section
namespace Concise.CompactAngularDistance
open Concise CompactProjectionOptimality HermitianCycles QuadranceSpread
open scoped InnerProductSpace

abbrev E := EuclideanSpace ℂ (Fin 3)
local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

def vectorAngle (x y : Homogeneous) : ℝ := Real.arccos (Real.sqrt (realPair x y))
def angularDistance (X Y : Ray) : ℝ := Real.arccos (Real.sqrt (overlap X Y))

@[simp] theorem angularDistance_mk (x y : Homogeneous) (hx : x ≠ 0) (hy : y ≠ 0) :
    angularDistance (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy) =
      vectorAngle x y := rfl

theorem vectorAngle_ratio (x y : Homogeneous) :
    vectorAngle x y = Real.arccos
      (‖signedHermitian true x y‖ / (‖feature x‖ * ‖feature y‖)) := by
  unfold vectorAngle realPair energy
  rw [Complex.normSq_eq_norm_sq, ← mul_pow, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

theorem vectorAngle_rescaling (x y : Homogeneous) (hx : x ≠ 0) (hy : y ≠ 0)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    vectorAngle (a • x) (b • y) = vectorAngle x y := by
  rw [vectorAngle, vectorAngle, realPair_rescaling x y hx hy a b ha hb]

theorem vectorAngle_comm (x y : Homogeneous) : vectorAngle x y = vectorAngle y x := by
  rw [vectorAngle_ratio, vectorAngle_ratio, signedHermitian_swap true x y]
  simp [mul_comm]

def phase (z : ℂ) : ℂ := Complex.exp (-((z.arg : ℂ) * Complex.I))

theorem phase_norm (z : ℂ) : ‖phase z‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_ne_zero (z : ℂ) : phase z ≠ 0 := by
  intro hz
  have h := phase_norm z
  simp [hz] at h

theorem phase_mul (z : ℂ) : phase z * z = (‖z‖ : ℂ) := by
  calc
    phase z * z = phase z * ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) := by
      rw [Complex.norm_mul_exp_arg_mul_I]
    _ = (‖z‖ : ℂ) := by
      rw [phase, Complex.exp_neg]
      field_simp

@[simp] theorem feature_smul (a : ℂ) (x : Homogeneous) : feature (a • x) = a • feature x := rfl

theorem real_inner_formula (x y : Homogeneous) :
    inner ℝ (feature x) (feature y) = (signedHermitian true x y).re := by
  change (inner ℂ (feature x) (feature y)).re = _
  rw [← pairing_eq_inner, signedHermitian_swap true x y]
  simp

theorem vectorAngle_le_angle (x y : Homogeneous) :
    vectorAngle x y ≤ InnerProductGeometry.angle (feature x) (feature y) := by
  rw [vectorAngle_ratio, InnerProductGeometry.angle, real_inner_formula]
  exact Real.arccos_le_arccos (div_le_div_of_nonneg_right (Complex.re_le_norm _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- A unit phase aligns a genuine complex representative with the middle ray,
including the zero mixed-pairing case. -/
theorem aligned_angle (x y : Homogeneous) :
    InnerProductGeometry.angle (feature (phase (signedHermitian true x y) • x)) (feature y) =
      vectorAngle x y := by
  rw [InnerProductGeometry.angle, real_inner_formula, pairing_smul_left, phase_mul,
    Complex.ofReal_re, feature_smul, norm_smul, phase_norm, one_mul, vectorAngle_ratio]

/-- The angular quotient obeys the triangle inequality by phase alignment and
the proved real Hilbert-space angle triangle inequality. -/
theorem angularDistance_triangle (X Y Z : Ray) :
    angularDistance X Z ≤ angularDistance X Y + angularDistance Y Z := by
  induction X using Projectivization.ind with
  | h x hx =>
    induction Y using Projectivization.ind with
    | h y hy =>
      induction Z using Projectivization.ind with
      | h z hz =>
        change vectorAngle x z ≤ vectorAngle x y + vectorAngle y z
        let a := phase (signedHermitian true x y)
        let c := phase (signedHermitian true z y)
        calc
          vectorAngle x z = vectorAngle (a • x) (c • z) :=
            (vectorAngle_rescaling x z hx hz a c (phase_ne_zero _) (phase_ne_zero _)).symm
          _ ≤ InnerProductGeometry.angle (feature (a • x)) (feature (c • z)) :=
            vectorAngle_le_angle _ _
          _ ≤ InnerProductGeometry.angle (feature (a • x)) (feature y) +
              InnerProductGeometry.angle (feature y) (feature (c • z)) :=
            InnerProductGeometry.angle_le_angle_add_angle _ _ _
          _ = vectorAngle x y + vectorAngle y z := by
            dsimp [a, c]
            have h1 := aligned_angle x y
            have h2 := aligned_angle z y
            simp only [feature_smul] at h1 h2
            rw [h1, InnerProductGeometry.angle_comm (feature y), h2, vectorAngle_comm z y]

theorem angularDistance_nonneg (X Y : Ray) : 0 ≤ angularDistance X Y := Real.arccos_nonneg _

theorem angularDistance_le_pi_div_two (X Y : Ray) : angularDistance X Y ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)

theorem angularDistance_comm (X Y : Ray) : angularDistance X Y = angularDistance Y X := by
  induction X using Projectivization.ind with
  | h x hx =>
    induction Y using Projectivization.ind with
    | h y hy => exact vectorAngle_comm x y

theorem realPair_self (x : Homogeneous) (hx : x ≠ 0) : realPair x x = 1 := by
  have he := ne_of_gt (energy_pos x hx)
  simp [realPair, diagonal_eq_energy, Complex.normSq_ofReal, he]

theorem angularDistance_self (X : Ray) : angularDistance X X = 0 := by
  induction X using Projectivization.ind with
  | h x hx => simp [angularDistance, realPair_self x hx]

/-- Separation follows from the complex Cauchy–Schwarz equality case. -/
theorem angularDistance_eq_zero (X Y : Ray) : angularDistance X Y = 0 ↔ X = Y := by
  constructor
  · induction X using Projectivization.ind with
    | h x hx =>
      induction Y using Projectivization.ind with
      | h y hy =>
        intro h
        rw [angularDistance_mk, vectorAngle_ratio, Real.arccos_eq_zero] at h
        have hd := mul_pos (norm_pos_iff.mpr (feature_ne_zero x hx))
          (norm_pos_iff.mpr (feature_ne_zero y hy))
        have hcs := norm_inner_le_norm (𝕜 := ℂ) (feature y) (feature x)
        rw [← pairing_eq_inner, mul_comm] at hcs
        have heq : ‖signedHermitian true x y‖ = ‖feature x‖ * ‖feature y‖ := by
          have hlo := (le_div_iff₀ hd).mp h
          linarith
        rw [pairing_eq_inner, mul_comm] at heq
        obtain ⟨a, _, ha⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ)
          (feature_ne_zero y hy) (feature_ne_zero x hx)).mp heq
        apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
        refine ⟨a, ?_⟩
        have hh := congrArg WithLp.ofLp ha
        exact hh.symm
  · rintro rfl
    exact angularDistance_self X

/-- A constructed angular metric on the actual projective ray quotient.
Its Riemannian Fubini–Study identification is a separate, still open theorem. -/
@[reducible] def angularMetric : MetricSpace Ray where
  dist := angularDistance
  dist_self := angularDistance_self
  dist_comm := angularDistance_comm
  dist_triangle := angularDistance_triangle
  eq_of_dist_eq_zero := fun h => angularDistance_eq_zero _ _ |>.mp h



/-- The constructed distance is the attained angular quotient by the actual
unit complex phases, not merely an arbitrary formula assigned to rays. -/
theorem unit_phase_angle_minimum (x y : Homogeneous) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a : ℂ, ‖a‖ = 1 ∧
      InnerProductGeometry.angle (feature (a • x)) (feature y) =
        angularDistance (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy) ∧
      ∀ b : ℂ, ‖b‖ = 1 →
        angularDistance (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy) ≤
          InnerProductGeometry.angle (feature (b • x)) (feature y) := by
  refine ⟨phase (signedHermitian true x y), phase_norm _, aligned_angle x y, ?_⟩
  intro b hb
  have hb0 : b ≠ 0 := by
    intro hz
    simp [hz] at hb
  have heq : vectorAngle (b • x) y = vectorAngle x y := by
    simpa using vectorAngle_rescaling x y hx hy b 1 hb0 one_ne_zero
  change vectorAngle x y ≤ _
  rw [← heq]
  exact vectorAngle_le_angle _ _

section AngularMetric
local instance : MetricSpace Ray := angularMetric

/-- The constructed angular metric has an attained point-to-polar-line
minimum on the actual projective subspace, including zero projection. -/
theorem angular_infDist_attained (X P : Ray) :
    ∃ Y : Ray, Y ∈ projectivePolarLine P ∧
      Metric.infDist X (projectivePolarLine P : Set Ray) = angularDistance X Y ∧
      angularDistance X Y = Real.arccos (Real.sqrt (1 - overlap X P)) := by
  obtain ⟨Y, hY, hvalue, hmax⟩ := projective_polarLine_attained_overlap X P
  refine ⟨Y, hY, ?_, ?_⟩
  · apply le_antisymm (Metric.infDist_le_dist_of_mem hY)
    apply (Metric.le_infDist (projectivePolarLine_nonempty P)).mpr
    intro Z hZ
    exact Real.arccos_le_arccos (Real.sqrt_le_sqrt (hmax Z hZ))
  · rw [angularDistance, hvalue]

theorem angular_infDist_formula (X P : Ray) :
    Metric.infDist X (projectivePolarLine P : Set Ray) =
      Real.arccos (Real.sqrt (1 - overlap X P)) := by
  obtain ⟨_, _, hmin, hvalue⟩ := angular_infDist_attained X P
  exact hmin.trans hvalue

/-- Exact source-shaped sine-square formula for the constructed angular
metric, with no assertion yet that it is the source's Riemannian FS metric. -/
theorem sin_sq_angular_infDist (X P : Ray) :
    Real.sin (Metric.infDist X (projectivePolarLine P : Set Ray)) ^ 2 = overlap X P := by
  rw [angular_infDist_formula]
  have hr := overlap_range X P
  have hn : 0 ≤ 1 - overlap X P := sub_nonneg.mpr hr.2
  have hs := Real.sq_sqrt hn
  have hsn := Real.sqrt_nonneg (1 - overlap X P)
  have hl : -1 ≤ Real.sqrt (1 - overlap X P) := by linarith
  have hu : Real.sqrt (1 - overlap X P) ≤ 1 := by nlinarith
  have ht := Real.sin_sq_add_cos_sq (Real.arccos (Real.sqrt (1 - overlap X P)))
  rw [Real.cos_arccos hl hu, hs] at ht
  linarith

theorem pointLineSpread_angular_infDist (x p : Homogeneous) (hx : x ≠ 0) (hp : p ≠ 0) :
    (pointLineSpread true x p).re =
      Real.sin (Metric.infDist (Projectivization.mk ℂ x hx) (polarLine p : Set Ray)) ^ 2 := by
  have h := sin_sq_angular_infDist (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ p hp)
  rw [projectivePolarLine_mk, overlap_mk] at h
  rw [pointLineSpread_eq_pairEta true x p ⟨diagonal_ne_zero x hx, diagonal_ne_zero p hp⟩,
    pairEta_eq_realPair, Complex.ofReal_re]
  exact h.symm

end AngularMetric

end Concise.CompactAngularDistance
