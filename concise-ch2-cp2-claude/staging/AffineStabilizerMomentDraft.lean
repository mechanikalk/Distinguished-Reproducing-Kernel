import Concise.ProjectorCovariance
import Concise.HamiltonianNormalization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! CDI3462–3481: actual affine stabilizer moment readout. The frame operator
is extended by zero on the base line, its skew-adjointness is proved for both
signed forms, and the moment is the existing actual projective trace moment.
The frame norm is the Euclidean Hermitian norm, not the Pi supremum norm.
No Hamiltonian differential identity or desired readout is assumed. -/
noncomputable section
namespace Concise.AffineStabilizerMomentDraft
open HermitianCycles GenericTraceProjectors
open scoped InnerProductSpace LinearAlgebra.Projectivization

def tailPair (u v : Affine) : ℂ := Drk.FPL.KernelJetCarrier.overlap u v

def feature (u : Affine) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 u

def energy (u : Affine) : ℝ := ‖feature u‖ ^ 2

theorem tailPair_eq_inner (u v : Affine) : tailPair u v = inner ℂ (feature v) (feature u) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [tailPair, Drk.FPL.KernelJetCarrier.overlap, feature, dotProduct, Fin.sum_univ_two]

theorem tailPair_self (u : Affine) : tailPair u u = (energy u : ℂ) := by
  rw [tailPair_eq_inner, inner_self_eq_norm_sq_to_K]
  simp [energy]

def tail : Homogeneous →ₗ[ℂ] Affine where
  toFun x := ![x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' a x := by ext i; fin_cases i <;> rfl

def includeTail : Affine →ₗ[ℂ] Homogeneous where
  toFun u := ![0, u 0, u 1]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' a u := by ext i; fin_cases i <;> simp

def extend (A : Module.End ℂ Affine) : Module.End ℂ Homogeneous :=
  includeTail.comp (A.comp tail)

theorem tail_affineLift (u : Affine) : tail (affineLift u) = u := by
  ext i; fin_cases i <;> rfl

theorem extend_affine (A : Module.End ℂ Affine) (u : Affine) :
    extend A (affineLift u) = includeTail (A u) := by
  simp only [extend, LinearMap.comp_apply, tail_affineLift]

theorem extend_base (A : Module.End ℂ Affine) : extend A HamiltonianNormalization.base = 0 := by
  have h : tail HamiltonianNormalization.base = 0 := by ext i; fin_cases i <;> rfl
  simp [extend, h]

def FrameSkewAdjoint (A : Module.End ℂ Affine) : Prop :=
  ∀ u v, tailPair (A u) v + tailPair u (A v) = 0

theorem pairing_extend_left (compact : Bool) (A : Module.End ℂ Affine) (x y : Homogeneous) :
    signedHermitian compact (extend A x) y = HamiltonianNormalization.sign compact * tailPair (A (tail x)) (tail y) := by
  cases compact <;> simp [signedHermitian, extend, includeTail, tail, HamiltonianNormalization.sign,
    tailPair, Drk.FPL.KernelJetCarrier.overlap, Fin.sum_univ_two]

theorem pairing_extend_right (compact : Bool) (A : Module.End ℂ Affine) (x y : Homogeneous) :
    signedHermitian compact x (extend A y) = HamiltonianNormalization.sign compact * tailPair (tail x) (A (tail y)) := by
  cases compact <;> simp [signedHermitian, extend, includeTail, tail, HamiltonianNormalization.sign,
    tailPair, Drk.FPL.KernelJetCarrier.overlap, Fin.sum_univ_two]

theorem extend_skew (compact : Bool) (A : Module.End ℂ Affine) (hA : FrameSkewAdjoint A) :
    ProjectorCovariance.SkewAdjoint (signedForm compact) (extend A) := by
  intro x y
  simp only [signedForm_apply, pairing_extend_left, pairing_extend_right]
  rw [← mul_add, hA, mul_zero]

def localForm (compact : Bool) : ArbitraryHermitianGeometry.HermitianForm Homogeneous :=
  HamiltonianNormalization.sign compact • signedForm compact

theorem sign_ne_zero (compact : Bool) : HamiltonianNormalization.sign compact ≠ 0 := by
  cases compact <;> norm_num [HamiltonianNormalization.sign]

theorem localForm_apply (compact : Bool) (x y : Homogeneous) :
    localForm compact x y = HamiltonianNormalization.sourceForm compact x y := by
  simp [localForm, LinearMap.smul_apply, signedForm_apply, HamiltonianNormalization.sourceForm]

theorem localForm_hermitian (compact : Bool) (x y : Homogeneous) :
    localForm compact y x = star (localForm compact x y) := by
  rw [localForm_apply, localForm_apply]
  rw [HamiltonianNormalization.sourceForm, HamiltonianNormalization.sourceForm,
    signedHermitian_swap compact x y, star_mul]
  cases compact <;> simp [HamiltonianNormalization.sign]

theorem extend_local_skew (compact : Bool) (A : Module.End ℂ Affine) (hA : FrameSkewAdjoint A) :
    ProjectorCovariance.SkewAdjoint (localForm compact) (extend A) :=
  (ProjectorCovariance.skew_form_scale_iff _ _ (sign_ne_zero compact) _).2 (extend_skew compact A hA)

theorem affineLift_nonzero (u : Affine) : affineLift u ≠ 0 := by
  intro h
  have he := congrFun h 0
  norm_num [affineLift] at he

def affineRay (u : Affine) : ℙ ℂ Homogeneous :=
  Projectivization.mk ℂ (affineLift u) (affineLift_nonzero u)

def affineMoment (compact : Bool) (A : Module.End ℂ Affine) (u : Affine) : ℂ :=
  ProjectorCovariance.rayMoment (localForm compact) (extend A) (affineRay u)

theorem affineMoment_eq_moment (compact : Bool) (A : Module.End ℂ Affine) (u : Affine) :
    affineMoment compact A u = ProjectorCovariance.moment (signedForm compact) (extend A) (affineLift u) := by
  rw [affineMoment, affineRay, ProjectorCovariance.rayMoment_mk]
  exact ProjectorCovariance.moment_form_scale _ _ (sign_ne_zero compact) _ _

theorem affineMoment_trace (compact : Bool) (A : Module.End ℂ Affine) (u : Affine) :
    affineMoment compact A u = Complex.I * LinearMap.trace ℂ Homogeneous
      (extend A * projector (localForm compact) (affineLift u)) := by
  rw [affineMoment, affineRay, ProjectorCovariance.rayMoment_mk, ProjectorCovariance.moment_trace]

theorem affineMoment_formula (compact : Bool) (A : Module.End ℂ Affine) (u : Affine) :
    affineMoment compact A u = Complex.I * HamiltonianNormalization.sign compact *
      (tailPair (A u) u / signedDenominator compact u u) := by
  rw [affineMoment_eq_moment]
  simp only [ProjectorCovariance.moment, signedForm_apply, pairing_extend_left, tail_affineLift, affine_pairing]
  ring

theorem affineRay_nonnull (compact : Bool) (u : Affine)
    (hu : signedDenominator compact u u ≠ 0) : ProjectorCovariance.RayNonNull (localForm compact) (affineRay u) := by
  rw [affineRay, ProjectorCovariance.rayNonNull_mk_iff, localForm_apply, HamiltonianNormalization.sourceForm_affine]
  exact mul_ne_zero (sign_ne_zero compact) hu

theorem affineMoment_real (compact : Bool) (A : Module.End ℂ Affine)
    (hA : FrameSkewAdjoint A) (u : Affine) :
    ((affineMoment compact A u).re : ℂ) = affineMoment compact A u :=
  ProjectorCovariance.rayMoment_real _ (localForm_hermitian compact) _ (extend_local_skew compact A hA) _

def centralFrame (compact : Bool) : Module.End ℂ Affine :=
  (-HamiltonianNormalization.sign compact * Complex.I) • (LinearMap.id : Module.End ℂ Affine)

theorem centralFrame_apply (compact : Bool) (u : Affine) :
    centralFrame compact u = (-HamiltonianNormalization.sign compact * Complex.I) • u := rfl

theorem centralFrame_skew (compact : Bool) : FrameSkewAdjoint (centralFrame compact) := by
  intro u v
  cases compact <;>
    simp [centralFrame_apply, HamiltonianNormalization.sign, tailPair, Drk.FPL.KernelJetCarrier.overlap,
      Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] <;> ring

theorem signedDenominator_energy (compact : Bool) (u : Affine) :
    signedDenominator compact u u = 1 + HamiltonianNormalization.sign compact * (energy u : ℂ) := by
  change 1 + HamiltonianNormalization.sign compact * tailPair u u = _
  rw [tailPair_self]

theorem centralFrame_readout (compact : Bool) (u : Affine) :
    affineMoment compact (centralFrame compact) u =
      (energy u : ℂ) / (1 + HamiltonianNormalization.sign compact * (energy u : ℂ)) := by
  rw [affineMoment_formula, signedDenominator_energy]
  have ht : tailPair (centralFrame compact u) u =
      (-HamiltonianNormalization.sign compact * Complex.I) * tailPair u u := by
    simp [centralFrame_apply, tailPair, Drk.FPL.KernelJetCarrier.overlap,
      Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    ring
  rw [ht, tailPair_self]
  calc
    _ = (-(HamiltonianNormalization.sign compact ^ 2) * (Complex.I ^ 2)) *
      ((energy u : ℂ) / (1 + HamiltonianNormalization.sign compact * (energy u : ℂ))) := by ring
    _ = _ := by rw [HamiltonianNormalization.sign_sq, Complex.I_sq]; ring

/-- Both displayed conclusions of CDI3462–3481, with their actual nonnull
projective domain, generator skewness, Euclidean norm and real-valued moment. -/
theorem affine_stabilizer_moment_readout (compact : Bool) (A : Module.End ℂ Affine)
    (hA : FrameSkewAdjoint A) (u : Affine) (hu : signedDenominator compact u u ≠ 0) :
    ProjectorCovariance.RayNonNull (localForm compact) (affineRay u) ∧
    ProjectorCovariance.SkewAdjoint (localForm compact) (extend A) ∧
    ((affineMoment compact A u).re : ℂ) = affineMoment compact A u ∧
    affineMoment compact A u = Complex.I * HamiltonianNormalization.sign compact *
      (tailPair (A u) u / signedDenominator compact u u) ∧
    FrameSkewAdjoint (centralFrame compact) ∧
    affineMoment compact (centralFrame compact) u =
      (‖feature u‖ ^ 2 : ℝ) / (1 + HamiltonianNormalization.sign compact * (‖feature u‖ ^ 2 : ℝ)) := by
  exact ⟨affineRay_nonnull compact u hu, extend_local_skew compact A hA,
    affineMoment_real compact A hA u, affineMoment_formula compact A u,
    centralFrame_skew compact, centralFrame_readout compact u⟩


/-- The local epsilon-B convention and the later B convention define the same
actual projective moment; this is proved using the nonzero global form scale. -/
theorem affineMoment_later_convention (compact : Bool) (A : Module.End ℂ Affine) (u : Affine) :
    affineMoment compact A u =
      ProjectorCovariance.rayMoment (signedForm compact) (extend A) (affineRay u) := by
  rw [affineRay, ProjectorCovariance.rayMoment_mk]
  exact affineMoment_eq_moment compact A u

def realSign (compact : Bool) : ℝ := if compact then 1 else -1

theorem sign_ofReal (compact : Bool) : (realSign compact : ℂ) = HamiltonianNormalization.sign compact := by
  cases compact <;> simp [realSign, HamiltonianNormalization.sign]

theorem signedDenominator_eq_real (compact : Bool) (u : Affine) :
    signedDenominator compact u u = ((1 + realSign compact * energy u : ℝ) : ℂ) := by
  rw [signedDenominator_energy]
  push_cast
  rw [sign_ofReal]

def Physical (compact : Bool) (u : Affine) : Prop := 0 < 1 + realSign compact * energy u

theorem physical_nonnull (compact : Bool) (u : Affine) (hu : Physical compact u) :
    signedDenominator compact u u ≠ 0 := by
  rw [signedDenominator_eq_real]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hu)

theorem compact_physical (u : Affine) : Physical true u := by
  change 0 < 1 + (1 : ℝ) * ‖feature u‖ ^ 2
  nlinarith [sq_nonneg ‖feature u‖]

theorem noncompact_physical_iff (u : Affine) : Physical false u ↔ ‖feature u‖ < 1 := by
  change 0 < 1 + (-1 : ℝ) * ‖feature u‖ ^ 2 ↔ ‖feature u‖ < 1
  constructor <;> intro h <;> nlinarith [norm_nonneg (feature u)]

theorem centralFrame_readout_real (compact : Bool) (u : Affine) :
    affineMoment compact (centralFrame compact) u =
      ((energy u / (1 + realSign compact * energy u) : ℝ) : ℂ) := by
  rw [centralFrame_readout]
  push_cast
  rw [sign_ofReal]

/-- Physical compact-chart and noncompact-ball version of the complete source
readout. The exact signed denominator guard is derived, not supplied separately. -/
theorem physical_stabilizer_moment_readout (compact : Bool) (A : Module.End ℂ Affine)
    (hA : FrameSkewAdjoint A) (u : Affine) (hu : Physical compact u) :
    ProjectorCovariance.RayNonNull (localForm compact) (affineRay u) ∧
    ProjectorCovariance.SkewAdjoint (localForm compact) (extend A) ∧
    affineMoment compact A u = Complex.I * HamiltonianNormalization.sign compact *
      (tailPair (A u) u / signedDenominator compact u u) ∧
    affineMoment compact (centralFrame compact) u =
      ((‖feature u‖ ^ 2 / (1 + realSign compact * ‖feature u‖ ^ 2) : ℝ) : ℂ) := by
  exact ⟨affineRay_nonnull compact u (physical_nonnull compact u hu),
    extend_local_skew compact A hA, affineMoment_formula compact A u,
    centralFrame_readout_real compact u⟩

end Concise.AffineStabilizerMomentDraft
