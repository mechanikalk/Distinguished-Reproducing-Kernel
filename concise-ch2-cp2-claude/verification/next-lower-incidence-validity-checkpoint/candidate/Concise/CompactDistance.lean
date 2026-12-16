import Concise.CompactAngularTopology
import Concise.ProjectionCoefficientSemantics

/-!
Source-facing compact distance and signed projection residuals.

CDI 300–327 invokes the standard projective distance formula with
`cos² d₊ = η₊`. We construct that locally normalized Fubini–Study distance
as the actual unit-phase angular quotient metric on projective rays. The
metric laws, phase minimum, natural quotient topology and attained polar-line
infimum are proved, rather than supplied as readout assumptions.

The complete local corollary CDI 4189–4210 is assembled below. This presentation
does not identify distance with a separately specified affine tensor's path
length, or with the doubled compact radial scale printed elsewhere (8439–8440).
-/
noncomputable section
namespace Concise.CompactDistance
open HermitianCycles QuadranceSpread CompactProjectionOptimality
open CompactAngularDistance CompactAngularTopology
local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

/-- The normalized FS metric is presented constructively by the verified
unit-phase angular quotient, with the undoubled convention of CDI 305–309. -/
@[reducible] def normalizedFSMetric : MetricSpace Ray := angularMetric

def normalizedFSDistance (X Y : Ray) : ℝ := angularDistance X Y

/-- Its topology is the independently defined nonzero-vector quotient topology. -/
theorem normalizedFS_topology : normalizedFSMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = quotientTopology :=
  quotientTopology_eq_angularTopology.symm

theorem normalizedFS_branch (X Y : Ray) :
    0 ≤ normalizedFSDistance X Y ∧ normalizedFSDistance X Y ≤ Real.pi / 2 :=
  ⟨angularDistance_nonneg X Y, angularDistance_le_pi_div_two X Y⟩

/-- Exact locally normalized compact pair-distance convention, CDI 305–309. -/
theorem cos_sq_normalizedFS (X Y : Ray) :
    Real.cos (normalizedFSDistance X Y) ^ 2 = overlap X Y := by
  have hr := overlap_range X Y
  have hs := Real.sq_sqrt hr.1
  have hn := Real.sqrt_nonneg (overlap X Y)
  have hl : -1 ≤ Real.sqrt (overlap X Y) := by linarith
  have hu : Real.sqrt (overlap X Y) ≤ 1 := by nlinarith
  change Real.cos (Real.arccos (Real.sqrt (overlap X Y))) ^ 2 = _
  rw [Real.cos_arccos hl hu, hs]

/-- The branch removes the cosine-square ambiguity and fixes the local scale. -/
theorem normalizedFS_unique (X Y : Ray) (d : ℝ) (h0 : 0 ≤ d)
    (hpi : d ≤ Real.pi / 2) (hcos : Real.cos d ^ 2 = overlap X Y) :
    d = normalizedFSDistance X Y := by
  have hcn : 0 ≤ Real.cos d := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩
  have hc : Real.cos d = Real.sqrt (overlap X Y) := by
    rw [← hcos, Real.sqrt_sq hcn]
  change d = Real.arccos (Real.sqrt (overlap X Y))
  rw [← hc, Real.arccos_cos h0 (by linarith [Real.pi_pos])]

/-- Actual attained quotient by unit complex representative phases. -/
theorem normalizedFS_phase_minimum (x y : Homogeneous) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a : ℂ, ‖a‖ = 1 ∧
      InnerProductGeometry.angle (feature (a • x)) (feature y) =
        normalizedFSDistance (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy) ∧
      ∀ b : ℂ, ‖b‖ = 1 →
        normalizedFSDistance (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy) ≤
          InnerProductGeometry.angle (feature (b • x)) (feature y) :=
  unit_phase_angle_minimum x y hx hy

local instance : MetricSpace Ray := normalizedFSMetric

/-- Distance to the actual polar projective line in the constructed FS metric. -/
def polarLineDistance (X P : Ray) : ℝ := Metric.infDist X (projectivePolarLine P : Set Ray)

/-- Attainment includes the zero-projection branch; no projected-vector guard. -/
theorem polarLineDistance_attained (X P : Ray) :
    ∃ Y : Ray, Y ∈ projectivePolarLine P ∧
      polarLineDistance X P = normalizedFSDistance X Y ∧
      normalizedFSDistance X Y = Real.arccos (Real.sqrt (1 - overlap X P)) :=
  angular_infDist_attained X P

theorem sin_sq_polarLineDistance (X P : Ray) :
    Real.sin (polarLineDistance X P) ^ 2 = overlap X P :=
  sin_sq_angular_infDist X P

/-- Whole compact clause CDI 4190–4195, as a real-valued complex identity.
Positive definiteness derives the source nonisotropic domains from x,p ≠ 0. -/
theorem compact_point_line_spread (x p : Homogeneous) (hx : x ≠ 0) (hp : p ≠ 0) :
    pointLineSpread true x p =
      ((Real.sin (polarLineDistance (Projectivization.mk ℂ x hx)
        (Projectivization.mk ℂ p hp)) ^ 2 : ℝ) : ℂ) := by
  rw [pointLineSpread_eq_pairEta true x p ⟨diagonal_ne_zero x hx, diagonal_ne_zero p hp⟩,
    pairEta_eq_realPair]
  have h := sin_sq_polarLineDistance (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ p hp)
  rw [overlap_mk] at h
  exact congrArg (fun r : ℝ => (r : ℂ)) h.symm

/-- Whole noncompact clause CDI 4196–4202: signed residual, no positive metric claim. -/
theorem noncompact_signed_residual (x p : Homogeneous) (hd : PairDomain false x p) :
    pointLineSpread false x p = GramTriangle.pairEta false x p :=
  pointLineSpread_eq_pairEta false x p hd

/-- Whole both-sign clause CDI 4203–4209, retaining the actual projected norm
and actual two-by-two Gram determinant. Projected vectors may vanish or be null. -/
theorem signed_normalized_retained_norm (compact : Bool) (x p : Homogeneous)
    (hd : PairDomain compact x p) :
    1 - pointLineSpread compact x p =
        signedHermitian compact (projected compact x p) (projected compact x p) /
          signedHermitian compact x x ∧
      1 - pointLineSpread compact x p =
        Matrix.det ![![signedHermitian compact x x, signedHermitian compact x p],
          ![signedHermitian compact p x, signedHermitian compact p p]] /
          (signedHermitian compact x x * signedHermitian compact p p) := by
  have hc : CubicCheckerCore.Holds ProjectionCoefficientCore.formula :=
    CubicCheckerCore.check_sound ProjectionCoefficientCore.certificate
      ProjectionCoefficientCore.formula ProjectionCoefficientCore.accepted
  have hq : 1 - pointLineSpread compact x p = quadrance compact x p :=
    (eq_sub_of_add_eq
      (ProjectionCoefficientSemantics.quadrance_add_spread_of_formula compact x p hd hc)).symm
  refine ⟨hq, ?_⟩
  rw [hq, quadrance, ProjectionCoefficientSemantics.projected_norm_of_formula compact x p hd.2 hc,
    div_div, gramDet2_eq_det, mul_comm (signedHermitian compact p p) (signedHermitian compact x x)]

/-- Entire CDI 4189–4210 under its local projective FS convention. The clauses
keep their own domains: compact nonzero rays, noncompact nonnull pair, and
both-sign nonnull original pair. No simultaneous compact/noncompact guard is added. -/
theorem compact_distance_and_noncompact_residual_readout :
    (∀ (x p : Homogeneous) (hx : x ≠ 0) (hp : p ≠ 0),
      pointLineSpread true x p =
        ((Real.sin (polarLineDistance (Projectivization.mk ℂ x hx)
          (Projectivization.mk ℂ p hp)) ^ 2 : ℝ) : ℂ)) ∧
    (∀ (x p : Homogeneous), PairDomain false x p →
      pointLineSpread false x p = GramTriangle.pairEta false x p) ∧
    (∀ (compact : Bool) (x p : Homogeneous), PairDomain compact x p →
      1 - pointLineSpread compact x p =
          signedHermitian compact (projected compact x p) (projected compact x p) /
            signedHermitian compact x x ∧
        1 - pointLineSpread compact x p =
          Matrix.det ![![signedHermitian compact x x, signedHermitian compact x p],
            ![signedHermitian compact p x, signedHermitian compact p p]] /
            (signedHermitian compact x x * signedHermitian compact p p)) :=
  ⟨compact_point_line_spread, noncompact_signed_residual, signed_normalized_retained_norm⟩

end Concise.CompactDistance
