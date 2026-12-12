import CH2HyperbolicMetric
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
Constructed metric on the actual positive-ray subset of complex projective
space for diag(1,-1,-1). Null and exterior rays are not in the metric domain.
The triangle inequality is supplied by the proved three-vector geometry, not
by an assumed distance law. Natural topology and Riemannian length
identification are separate obligations and are not asserted here.
-/
noncomputable section
namespace Concise.PositiveRayMetricDraft
open HermitianCycles PositiveConeDraft HyperbolicMetricDraft

abbrev Ray := Projectivization ℂ Homogeneous

def HasPositiveRepresentative (X : Ray) : Prop :=
  ∃ x : Homogeneous, ∃ hx : Positive x,
    Projectivization.mk ℂ x (positive_nonzero x hx) = X

/-- A subtype of the actual projective quotient, not a new scalar carrier. -/
abbrev PositiveRay := {X : Ray // HasPositiveRepresentative X}

def mk (x : Homogeneous) (hx : Positive x) : PositiveRay :=
  ⟨Projectivization.mk ℂ x (positive_nonzero x hx), x, hx, rfl⟩

theorem exists_rep (X : PositiveRay) : ∃ x : Homogeneous, ∃ hx : Positive x, mk x hx = X := by
  obtain ⟨x, hx, he⟩ := X.property
  exact ⟨x, hx, Subtype.ext he⟩

/-- Positivity is intrinsic to the projective point: every nonzero
representative of a positive ray is positive. -/
theorem positive_of_mk_eq (x : Homogeneous) (hx : x ≠ 0) (X : PositiveRay)
    (he : Projectivization.mk ℂ x hx = X.val) : Positive x := by
  obtain ⟨y, hy, hyX⟩ := X.property
  have hxy := he.trans hyX.symm
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ x y hx (positive_nonzero y hy)).mp hxy
  rw [← ha]
  exact positive_smul (a : ℂ) a.ne_zero y hy

/-- The scalar pair modulus descends by actual projective equivalence.
This function alone assigns no metric to nonpositive rays. -/
def rayOverlap : Ray → Ray → ℝ :=
  Quotient.lift₂ (fun x y : {v : Homogeneous // v ≠ 0} => realPair x y)
    (by
      rintro x x' y y' ⟨a, ha⟩ ⟨b, hb⟩
      dsimp at ha hb ⊢
      rw [← ha, ← hb]
      exact realPair_rescaling _ _ (a : ℂ) (b : ℂ) a.ne_zero b.ne_zero)

@[simp] theorem rayOverlap_mk (x y : Homogeneous) (hx : x ≠ 0) (hy : y ≠ 0) :
    rayOverlap (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy) = realPair x y := rfl

def distance (X Y : PositiveRay) : ℝ :=
  2 * Real.arcosh (Real.sqrt (rayOverlap X.val Y.val))

@[simp] theorem distance_mk (x y : Homogeneous) (hx : Positive x) (hy : Positive y) :
    distance (mk x hx) (mk y hy) = vectorDistance x y := rfl

theorem vectorDistance_comm (x y : Homogeneous) : vectorDistance x y = vectorDistance y x := by
  have he : realPair x y = realPair y x := by
    unfold realPair
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_pair_comm x y, mul_comm]
  simp only [vectorDistance, pairArg, he]

theorem realPair_self (x : Homogeneous) (hx : Positive x) : realPair x x = 1 := by
  simp [realPair, diagonal_eq_energy, Complex.normSq_ofReal, ne_of_gt hx]

theorem vectorDistance_self (x : Homogeneous) (hx : Positive x) : vectorDistance x x = 0 := by
  simp [vectorDistance, pairArg, realPair_self x hx]

theorem vectorDistance_zero_proportional (x y : Homogeneous)
    (hx : Positive x) (hy : Positive y) (hzero : vectorDistance x y = 0) :
    x = (signedHermitian false x y / signedHermitian false y y) • y := by
  have ha : Real.arcosh (pairArg x y) = 0 := by
    change 2 * Real.arcosh (pairArg x y) = 0 at hzero
    linarith
  have hs : Real.sqrt (realPair x y) = 1 :=
    (Real.arcosh_eq_zero_iff (pairArg_ge_one x y hx hy)).mp ha
  have hsq := Real.sq_sqrt (show 0 ≤ realPair x y by linarith [realPair_ge_one x y hx hy])
  rw [hs] at hsq
  have hr : realPair x y = 1 := by simpa using hsq.symm
  exact (realPair_eq_one_iff_proportional x y hx hy).mp hr

theorem distance_nonneg (X Y : PositiveRay) : 0 ≤ distance X Y := by
  obtain ⟨x, hx, rfl⟩ := exists_rep X
  obtain ⟨y, hy, rfl⟩ := exists_rep Y
  exact mul_nonneg (by norm_num) (Real.arcosh_nonneg (pairArg_ge_one x y hx hy))

theorem distance_self (X : PositiveRay) : distance X X = 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_rep X
  exact vectorDistance_self x hx

theorem distance_comm (X Y : PositiveRay) : distance X Y = distance Y X := by
  obtain ⟨x, hx, rfl⟩ := exists_rep X
  obtain ⟨y, hy, rfl⟩ := exists_rep Y
  exact vectorDistance_comm x y

theorem distance_triangle (X Y Z : PositiveRay) :
    distance X Z ≤ distance X Y + distance Y Z := by
  obtain ⟨x, hx, rfl⟩ := exists_rep X
  obtain ⟨y, hy, rfl⟩ := exists_rep Y
  obtain ⟨z, hz, rfl⟩ := exists_rep Z
  exact vectorDistance_triangle x y z hx hy hz

theorem distance_eq_zero (X Y : PositiveRay) : distance X Y = 0 ↔ X = Y := by
  constructor
  · obtain ⟨x, hx, rfl⟩ := exists_rep X
    obtain ⟨y, hy, rfl⟩ := exists_rep Y
    intro h
    have hp := vectorDistance_zero_proportional x y hx hy h
    apply Subtype.ext
    exact (Projectivization.mk_eq_mk_iff' ℂ x y (positive_nonzero x hx)
      (positive_nonzero y hy)).mpr ⟨_, hp.symm⟩
  · rintro rfl
    exact distance_self X

/-- An actual metric on positive projective rays, with the source factor two.
Its topology is not yet identified with the natural quotient/subspace topology. -/
@[reducible] def positiveMetric : MetricSpace PositiveRay where
  dist := distance
  dist_self := distance_self
  dist_comm := distance_comm
  dist_triangle := distance_triangle
  eq_of_dist_eq_zero := fun h => (distance_eq_zero _ _).mp h

theorem overlap_ge_one (X Y : PositiveRay) : 1 ≤ rayOverlap X.val Y.val := by
  obtain ⟨x, hx, rfl⟩ := exists_rep X
  obtain ⟨y, hy, rfl⟩ := exists_rep Y
  exact realPair_ge_one x y hx hy

theorem sqrt_overlap_ge_one (X Y : PositiveRay) :
    1 ≤ Real.sqrt (rayOverlap X.val Y.val) := by
  simpa using Real.sqrt_le_sqrt (overlap_ge_one X Y)

theorem cosh_readout (X Y : PositiveRay) :
    Real.cosh (distance X Y / 2) ^ 2 = rayOverlap X.val Y.val := by
  obtain ⟨x, hx, rfl⟩ := exists_rep X
  obtain ⟨y, hy, rfl⟩ := exists_rep Y
  change Real.cosh ((2 * Real.arcosh (pairArg x y)) / 2) ^ 2 = realPair x y
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.cosh_arcosh (pairArg_ge_one x y hx hy)]
  exact Real.sq_sqrt (by linarith [realPair_ge_one x y hx hy])

/-- The actual source ball chart maps into the actual positive-ray domain. -/
def affinePoint (z : Affine) (hz : Complex.normSq (z 0) + Complex.normSq (z 1) < 1) :
    PositiveRay := mk (affineLift z) ((positive_affineLift_iff z).mpr hz)

theorem affinePoint_injective (u v : Affine)
    (hu : Complex.normSq (u 0) + Complex.normSq (u 1) < 1)
    (hv : Complex.normSq (v 0) + Complex.normSq (v 1) < 1)
    (h : affinePoint u hu = affinePoint v hv) : u = v := by
  have he := congrArg Subtype.val h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ (affineLift u) (affineLift v)
    (positive_nonzero _ ((positive_affineLift_iff u).mpr hu))
    (positive_nonzero _ ((positive_affineLift_iff v).mpr hv))).mp he
  have ha0 := congrFun ha 0
  have ha1 : a = 1 := by simpa [affineLift] using ha0
  rw [ha1, one_smul] at ha
  ext i
  fin_cases i
  · simpa [affineLift] using (congrFun ha 1).symm
  · simpa [affineLift] using (congrFun ha 2).symm

/-- Source-shaped noncompact readout on legal ball points for the constructed
positive-projective metric, with its stated factor-two convention. -/
theorem affine_cosh_readout (u v : Affine)
    (hu : Complex.normSq (u 0) + Complex.normSq (u 1) < 1)
    (hv : Complex.normSq (v 0) + Complex.normSq (v 1) < 1) :
    Real.cosh (distance (affinePoint u hu) (affinePoint v hv) / 2) ^ 2 =
      (GramTriangle.pairEta false (affineLift u) (affineLift v)).re := by
  rw [pairEta_eq_realPair, Complex.ofReal_re]
  exact cosh_readout (affinePoint u hu) (affinePoint v hv)

/-- The readout uses the distance field of the constructed metric itself. -/
theorem metric_affine_cosh_readout (u v : Affine)
    (hu : Complex.normSq (u 0) + Complex.normSq (u 1) < 1)
    (hv : Complex.normSq (v 0) + Complex.normSq (v 1) < 1) :
    letI : MetricSpace PositiveRay := positiveMetric
    Real.cosh (dist (affinePoint u hu) (affinePoint v hv) / 2) ^ 2 =
      (GramTriangle.pairEta false (affineLift u) (affineLift v)).re :=
  affine_cosh_readout u v hu hv

end Concise.PositiveRayMetricDraft
