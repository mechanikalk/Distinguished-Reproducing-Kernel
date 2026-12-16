import Concise.GenericTraceProjectors
import Concise.CarriedTransport

/-!
CDI3410–3423: actual projector, centered-projector and moment covariance.
The arbitrary complex carrier and sesquilinear form are preexisting data;
form preservation is the defining unitary-lift condition, not a supplied
covariance law. The moment is the literal ratio and is identified with an
actual endomorphism trace. Source-facing statements retain the nonnull locus.
No Hamiltonian identity, differential-form normalization, Lie-algebra closure,
internal geometric certificate or scalar-foundation elimination is asserted.
-/

noncomputable section
namespace Concise.ProjectorCovarianceDraft
open ArbitraryHermitianGeometry GenericTraceProjectors
open scoped LinearAlgebra.Projectivization Matrix
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def SkewAdjoint (B : HermitianForm V) (A : Module.End ℂ V) : Prop :=
  ∀ x y, B (A x) y + B x (A y) = 0

def Preserves (B : HermitianForm V) (g : V ≃ₗ[ℂ] V) : Prop :=
  ∀ x y, B (g x) (g y) = B x y

def moment (B : HermitianForm V) (A : Module.End ℂ V) (z : V) : ℂ :=
  Complex.I * (B (A z) z / B z z)

theorem nonnull_transport (B : HermitianForm V) (g : V ≃ₗ[ℂ] V)
    (hg : Preserves B g) (z : V) (hz : B z z ≠ 0) : B (g z) (g z) ≠ 0 := by
  rwa [hg z z]

theorem pairing_pullback (B : HermitianForm V) (g : V ≃ₗ[ℂ] V)
    (hg : Preserves B g) (x z : V) : B x (g z) = B (g.symm x) z := by
  simpa only [g.apply_symm_apply] using hg (g.symm x) z

theorem projector_covariance (B : HermitianForm V) (g : V ≃ₗ[ℂ] V)
    (hg : Preserves B g) (z : V) : projector B (g z) = g.conj (projector B z) := by
  ext x
  simp only [LinearEquiv.conj_apply_apply, projector_action, map_smul]
  rw [pairing_pullback B g hg, hg z z]

theorem conj_one (g : V ≃ₗ[ℂ] V) : g.conj (1 : Module.End ℂ V) = 1 := by
  ext x
  simp only [LinearEquiv.conj_apply_apply, Module.End.one_apply, g.apply_symm_apply]

theorem centered_covariance (B : HermitianForm V) (g : V ≃ₗ[ℂ] V)
    (hg : Preserves B g) (z : V) : centered B (g z) = g.conj (centered B z) := by
  rw [centered, centered, map_sub, map_smul, projector_covariance B g hg, conj_one]

theorem skew_conjugate (B : HermitianForm V) (g : V ≃ₗ[ℂ] V)
    (hg : Preserves B g) (A : Module.End ℂ V) (hA : SkewAdjoint B A) :
    SkewAdjoint B (g.symm.conj A) := by
  intro x y
  have hx := hg (g.symm (A (g x))) y
  have hy := hg x (g.symm (A (g y)))
  simp only [g.apply_symm_apply] at hx hy
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm]
  rw [← hx, ← hy]
  exact hA (g x) (g y)

theorem moment_covariance (B : HermitianForm V) (g : V ≃ₗ[ℂ] V)
    (hg : Preserves B g) (A : Module.End ℂ V) (z : V) :
    moment B A (g z) = moment B (g.symm.conj A) z := by
  simp only [moment, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm]
  rw [pairing_pullback B g hg, hg z z]

theorem moment_star (B : HermitianForm V) (hB : ∀ x y, B y x = star (B x y))
    (A : Module.End ℂ V) (hA : SkewAdjoint B A) (z : V) :
    star (moment B A z) = moment B A z := by
  have hn : star (B (A z) z) = -B (A z) z := by
    rw [← hB (A z) z]
    exact eq_neg_of_add_eq_zero_right (hA z z)
  have hd : star (B z z) = B z z := (hB z z).symm
  simp only [moment, star_mul, star_div₀, hn, hd]
  simp
  ring

theorem moment_real (B : HermitianForm V) (hB : ∀ x y, B y x = star (B x y))
    (A : Module.End ℂ V) (hA : SkewAdjoint B A) (z : V) :
    ((moment B A z).re : ℂ) = moment B A z :=
  Complex.conj_eq_iff_re.mp (moment_star B hB A hA z)

theorem moment_form_scale (B : HermitianForm V) (c : ℂ) (hc : c ≠ 0)
    (A : Module.End ℂ V) (z : V) : moment (c • B) A z = moment B A z := by
  simp only [moment, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hc]

theorem centered_form_scale (B : HermitianForm V) (c : ℂ) (hc : c ≠ 0) (z : V) :
    centered (c • B) z = centered B z := by
  rw [centered, centered, projector_form_scale B c hc]

/-- The complete three displayed CDI3410–3423 equalities, before domain restriction. -/
theorem projector_coadjoint_covariance (B : HermitianForm V) (g : V ≃ₗ[ℂ] V)
    (hg : Preserves B g) (A : Module.End ℂ V) (z : V) :
    projector B (g z) = g.conj (projector B z) ∧
    centered B (g z) = g.conj (centered B z) ∧
    moment B A (g z) = moment B (g.symm.conj A) z :=
  ⟨projector_covariance B g hg z, centered_covariance B g hg z,
    moment_covariance B g hg A z⟩

/-- Original source locus, with transformed domains, skewness and real readouts derived. -/
theorem source_covariance (B : HermitianForm V) (hB : ∀ x y, B y x = star (B x y))
    (g : V ≃ₗ[ℂ] V) (hg : Preserves B g) (A : Module.End ℂ V) (hA : SkewAdjoint B A)
    (z : V) (hz : B z z ≠ 0) :
    B (g z) (g z) ≠ 0 ∧ SkewAdjoint B (g.symm.conj A) ∧
    ((moment B A (g z)).re : ℂ) = moment B A (g z) ∧
    ((moment B (g.symm.conj A) z).re : ℂ) = moment B (g.symm.conj A) z ∧
    projector B (g z) = g.conj (projector B z) ∧
    centered B (g z) = g.conj (centered B z) ∧
    moment B A (g z) = moment B (g.symm.conj A) z :=
  ⟨nonnull_transport B g hg z hz, skew_conjugate B g hg A hA,
    moment_real B hB A hA (g z), moment_real B hB _ (skew_conjugate B g hg A hA) z,
    projector_coadjoint_covariance B g hg A z⟩

section Finite
variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem end_mul_rankOne (B : HermitianForm V) (A : Module.End ℂ V) (z w : V) :
    A * rankOne B z w = rankOne B (A z) w := by
  ext x
  simp only [Module.End.mul_apply, rankOne_action, map_smul]

theorem trace_end_projector (B : HermitianForm V) (A : Module.End ℂ V) (z : V) :
    LinearMap.trace ℂ V (A * projector B z) = B (A z) z / B z z := by
  rw [projector, mul_smul_comm, end_mul_rankOne, map_smul, rankOne_trace, smul_eq_mul]
  exact (div_eq_inv_mul _ _).symm

theorem moment_trace (B : HermitianForm V) (A : Module.End ℂ V) (z : V) :
    moment B A z = Complex.I * LinearMap.trace ℂ V (A * projector B z) := by
  rw [trace_end_projector]
  rfl

end Finite


theorem pairing_smul (B : HermitianForm V) (a b : ℂ) (x y : V) :
    B (a • x) (b • y) = a * star b * B x y := by
  simp only [map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ,
    starRingEnd_apply, smul_eq_mul]
  ring

theorem nonnull_scale_iff (B : HermitianForm V) (z : V) (a : ℂ) (ha : a ≠ 0) :
    B (a • z) (a • z) ≠ 0 ↔ B z z ≠ 0 := by
  rw [pairing_smul]
  simp [ha]

/-- Data totalization on an isotropic ray is zero; source claims below
retain `RayNonNull`. This lemma only permits the actual projective quotient. -/
theorem projector_scale_total (B : HermitianForm V) (z : V) (a : ℂ) (ha : a ≠ 0) :
    projector B (a • z) = projector B z := by
  by_cases hz : B z z = 0
  · simp only [projector, pairing_smul, hz, mul_zero, inv_zero, zero_smul]
  · exact projector_scale B z a ha hz

def rayProjector (B : HermitianForm V) : ℙ ℂ V → Module.End ℂ V :=
  Projectivization.lift (fun z => projector B z.val) (by
    intro a b c h
    have hc : c ≠ 0 := by
      intro hc
      apply a.property
      rw [h, hc, zero_smul]
    change projector B a.val = projector B b.val
    rw [h]
    exact projector_scale_total B b.val c hc)

theorem rayProjector_mk (B : HermitianForm V) (z : V) (hz : z ≠ 0) :
    rayProjector B (Projectivization.mk ℂ z hz) = projector B z := rfl

def RayNonNull (B : HermitianForm V) (p : ℙ ℂ V) : Prop :=
  ∃ (z : V) (hz : z ≠ 0), Projectivization.mk ℂ z hz = p ∧ B z z ≠ 0

theorem rayNonNull_mk_iff (B : HermitianForm V) (z : V) (hz : z ≠ 0) :
    RayNonNull B (Projectivization.mk ℂ z hz) ↔ B z z ≠ 0 := by
  constructor
  · rintro ⟨w, hw, he, hww⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ w z hw hz).1 he
    rw [← ha] at hww
    exact (nonnull_scale_iff B z (a : ℂ) a.ne_zero).1 hww
  · intro h
    exact ⟨z, hz, rfl, h⟩

def rayAction (g : V ≃ₗ[ℂ] V) : ℙ ℂ V → ℙ ℂ V :=
  Projectivization.map g.toLinearMap g.injective

theorem rayAction_mk (g : V ≃ₗ[ℂ] V) (z : V) (hz : z ≠ 0) :
    rayAction g (Projectivization.mk ℂ z hz) =
      Projectivization.mk ℂ (g z) (by simpa only [g.map_zero] using g.injective.ne hz) := rfl

theorem ray_nonnull_transport (B : HermitianForm V) (g : V ≃ₗ[ℂ] V)
    (hg : Preserves B g) (p : ℙ ℂ V) (hp : RayNonNull B p) :
    RayNonNull B (rayAction g p) := by
  rcases hp with ⟨z, hz, rfl, hzz⟩
  rw [rayAction_mk, rayNonNull_mk_iff]
  exact nonnull_transport B g hg z hzz

def rayCentered (B : HermitianForm V) (p : ℙ ℂ V) : Module.End ℂ V :=
  rayProjector B p - (1 / 3 : ℂ) • 1

theorem rayCentered_mk (B : HermitianForm V) (z : V) (hz : z ≠ 0) :
    rayCentered B (Projectivization.mk ℂ z hz) = centered B z := rfl

theorem rayProjector_covariance (B : HermitianForm V) (g : V ≃ₗ[ℂ] V)
    (hg : Preserves B g) (p : ℙ ℂ V) :
    rayProjector B (rayAction g p) = g.conj (rayProjector B p) := by
  induction p using Projectivization.ind with
  | h z hz =>
    rw [rayAction_mk, rayProjector_mk, rayProjector_mk]
    exact projector_covariance B g hg z

theorem rayCentered_covariance (B : HermitianForm V) (g : V ≃ₗ[ℂ] V)
    (hg : Preserves B g) (p : ℙ ℂ V) :
    rayCentered B (rayAction g p) = g.conj (rayCentered B p) := by
  rw [rayCentered, rayCentered, map_sub, map_smul, rayProjector_covariance B g hg, conj_one]

theorem rayProjector_form_scale (B : HermitianForm V) (c : ℂ) (hc : c ≠ 0) (p : ℙ ℂ V) :
    rayProjector (c • B) p = rayProjector B p := by
  induction p using Projectivization.ind with
  | h z hz => exact projector_form_scale B c hc z

/-- A scalar change of linear lift; unit phases are the unitary subcase. -/
def scaledLift (a : ℂˣ) (g : V ≃ₗ[ℂ] V) : V ≃ₗ[ℂ] V :=
  g.trans (LinearEquiv.smulOfUnit a)

theorem scaledLift_apply (a : ℂˣ) (g : V ≃ₗ[ℂ] V) (x : V) :
    scaledLift a g x = (a : ℂ) • g x := rfl

theorem scaledLift_symm_apply (a : ℂˣ) (g : V ≃ₗ[ℂ] V) (x : V) :
    (scaledLift a g).symm x = g.symm ((↑a⁻¹ : ℂ) • x) := rfl

theorem rayAction_lift_independent (a : ℂˣ) (g : V ≃ₗ[ℂ] V) :
    rayAction (scaledLift a g) = rayAction g := by
  funext p
  induction p using Projectivization.ind with
  | h z hz =>
    rw [rayAction_mk, rayAction_mk]
    apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2
    exact ⟨a, rfl⟩

theorem conjugation_lift_independent (a : ℂˣ) (g : V ≃ₗ[ℂ] V) (A : Module.End ℂ V) :
    (scaledLift a g).conj A = g.conj A := by
  ext x
  simp only [LinearEquiv.conj_apply_apply, scaledLift_apply, scaledLift_symm_apply,
    map_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem coadjoint_lift_independent (a : ℂˣ) (g : V ≃ₗ[ℂ] V) (A : Module.End ℂ V) :
    (scaledLift a g).symm.conj A = g.symm.conj A := by
  ext x
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, scaledLift_apply,
    scaledLift_symm_apply, map_smul, smul_smul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_smul]

theorem unitary_lift_phase (B : HermitianForm V) (g : V ≃ₗ[ℂ] V)
    (hg : Preserves B g) (a : ℂˣ) (ha : (a : ℂ) * star (a : ℂ) = 1) :
    Preserves B (scaledLift a g) := by
  intro x y
  rw [scaledLift_apply, scaledLift_apply, pairing_smul, ha, one_mul, hg x y]

section FiniteRays
variable [FiniteDimensional ℂ V]

/-- Literal trace of the quotient projector; its representative readout is
proved to be the source ratio, rather than defining any desired covariance. -/
def rayMoment (B : HermitianForm V) (A : Module.End ℂ V) (p : ℙ ℂ V) : ℂ :=
  Complex.I * LinearMap.trace ℂ V (A * rayProjector B p)

theorem rayMoment_mk (B : HermitianForm V) (A : Module.End ℂ V) (z : V) (hz : z ≠ 0) :
    rayMoment B A (Projectivization.mk ℂ z hz) = moment B A z :=
  (moment_trace B A z).symm

theorem moment_of_same_ray (B : HermitianForm V) (A : Module.End ℂ V) (z w : V)
    (hz : z ≠ 0) (hw : w ≠ 0)
    (h : Projectivization.mk ℂ z hz = Projectivization.mk ℂ w hw) :
    moment B A z = moment B A w := by
  rw [← rayMoment_mk B A z hz, ← rayMoment_mk B A w hw, h]

theorem rayMoment_covariance (B : HermitianForm V) (g : V ≃ₗ[ℂ] V)
    (hg : Preserves B g) (A : Module.End ℂ V) (p : ℙ ℂ V) :
    rayMoment B A (rayAction g p) = rayMoment B (g.symm.conj A) p := by
  induction p using Projectivization.ind with
  | h z hz =>
    rw [rayAction_mk, rayMoment_mk, rayMoment_mk]
    exact moment_covariance B g hg A z

theorem rayMoment_real (B : HermitianForm V) (hB : ∀ x y, B y x = star (B x y))
    (A : Module.End ℂ V) (hA : SkewAdjoint B A) (p : ℙ ℂ V) :
    ((rayMoment B A p).re : ℂ) = rayMoment B A p := by
  induction p using Projectivization.ind with
  | h z hz =>
    rw [rayMoment_mk]
    exact moment_real B hB A hA z

omit [FiniteDimensional ℂ V] in
theorem rayMoment_form_scale (B : HermitianForm V) (c : ℂ) (hc : c ≠ 0)
    (A : Module.End ℂ V) (p : ℙ ℂ V) : rayMoment (c • B) A p = rayMoment B A p := by
  rw [rayMoment, rayMoment, rayProjector_form_scale B c hc]

/-- All three source clauses on the actual projectivization, with the original
nonnull/skew domain and real moment components explicitly retained. -/
theorem projective_source_covariance (B : HermitianForm V)
    (hB : ∀ x y, B y x = star (B x y)) (g : V ≃ₗ[ℂ] V) (hg : Preserves B g)
    (A : Module.End ℂ V) (hA : SkewAdjoint B A) (p : ℙ ℂ V) (hp : RayNonNull B p) :
    RayNonNull B (rayAction g p) ∧ SkewAdjoint B (g.symm.conj A) ∧
    ((rayMoment B A (rayAction g p)).re : ℂ) = rayMoment B A (rayAction g p) ∧
    rayProjector B (rayAction g p) = g.conj (rayProjector B p) ∧
    rayCentered B (rayAction g p) = g.conj (rayCentered B p) ∧
    rayMoment B A (rayAction g p) = rayMoment B (g.symm.conj A) p :=
  ⟨ray_nonnull_transport B g hg p hp, skew_conjugate B g hg A hA,
    rayMoment_real B hB A hA _, rayProjector_covariance B g hg p,
    rayCentered_covariance B g hg p, rayMoment_covariance B g hg A p⟩

end FiniteRays


theorem rayNonNull_form_scale_iff (B : HermitianForm V) (c : ℂ) (hc : c ≠ 0) (p : ℙ ℂ V) :
    RayNonNull (c • B) p ↔ RayNonNull B p := by
  induction p using Projectivization.ind with
  | h z hz =>
    rw [rayNonNull_mk_iff, rayNonNull_mk_iff]
    change c * B z z ≠ 0 ↔ B z z ≠ 0
    simp [hc]

theorem skew_form_scale_iff (B : HermitianForm V) (c : ℂ) (hc : c ≠ 0)
    (A : Module.End ℂ V) : SkewAdjoint (c • B) A ↔ SkewAdjoint B A := by
  constructor
  · intro h x y
    have he := h x y
    change c * B (A x) y + c * B x (A y) = 0 at he
    rw [← mul_add] at he
    exact (mul_eq_zero.mp he).resolve_left hc
  · intro h x y
    change c * B (A x) y + c * B x (A y) = 0
    rw [← mul_add, h x y, mul_zero]

section SignedMatrices
open HermitianCycles

def matrixMoment (compact : Bool) (A : TraceProjectors.Operator) (z : Homogeneous) : ℂ :=
  Complex.I * Matrix.trace (A * TraceProjectors.projector compact z)

theorem matrixMoment_eq_moment (compact : Bool) (A : TraceProjectors.Operator)
    (z : Homogeneous) :
    matrixMoment compact A z = moment (signedForm compact) (Matrix.toLin' A) z := by
  rw [matrixMoment, moment_trace, ← Matrix.trace_toLin'_eq]
  simp only [Matrix.toLin'_mul, signed_matrix_projector]
  rfl

theorem matrixMoment_ratio (compact : Bool) (A : TraceProjectors.Operator) (z : Homogeneous) :
    matrixMoment compact A z =
      Complex.I * (signedHermitian compact (A *ᵥ z) z / signedHermitian compact z z) := by
  rw [matrixMoment_eq_moment]
  simp only [moment, signedForm_apply, Matrix.toLin'_apply]

theorem signed_preserves (compact : Bool) (g : Homogeneous ≃ₗ[ℂ] Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y) :
    Preserves (signedForm compact) g := by
  intro x y
  simpa only [signedForm_apply] using hg x y

/-- Literal 3×3 conjugation, not merely equality of trace readouts. -/
theorem matrix_projector_covariance (compact : Bool) (g : Homogeneous ≃ₗ[ℂ] Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y)
    (z : Homogeneous) :
    TraceProjectors.projector compact (g z) =
      LinearMap.toMatrix' g.toLinearMap * TraceProjectors.projector compact z *
        LinearMap.toMatrix' g.symm.toLinearMap := by
  apply Matrix.toLin'.injective
  simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', signed_matrix_projector]
  exact projector_covariance (signedForm compact) g (signed_preserves compact g hg) z

theorem matrix_centered_covariance (compact : Bool) (g : Homogeneous ≃ₗ[ℂ] Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y)
    (z : Homogeneous) :
    TraceProjectors.centered compact (g z) =
      LinearMap.toMatrix' g.toLinearMap * TraceProjectors.centered compact z *
        LinearMap.toMatrix' g.symm.toLinearMap := by
  apply Matrix.toLin'.injective
  simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', signed_matrix_centered]
  exact centered_covariance (signedForm compact) g (signed_preserves compact g hg) z

theorem matrix_moment_covariance (compact : Bool) (g : Homogeneous ≃ₗ[ℂ] Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y)
    (A : TraceProjectors.Operator) (z : Homogeneous) :
    matrixMoment compact A (g z) =
      matrixMoment compact (LinearMap.toMatrix' g.symm.toLinearMap * A *
        LinearMap.toMatrix' g.toLinearMap) z := by
  simp only [matrixMoment_eq_moment, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  simpa only [LinearEquiv.symm_conj_apply] using
    moment_covariance (signedForm compact) g (signed_preserves compact g hg) (Matrix.toLin' A) z

/-- Actual matrices on the original nonnull signed domain; no ball guard is imposed. -/
theorem signed_source_covariance (compact : Bool) (g : Homogeneous ≃ₗ[ℂ] Homogeneous)
    (hg : ∀ x y, signedHermitian compact (g x) (g y) = signedHermitian compact x y)
    (A : TraceProjectors.Operator) (hA : SkewAdjoint (signedForm compact) (Matrix.toLin' A))
    (z : Homogeneous) (hz : signedHermitian compact z z ≠ 0) :
    signedHermitian compact (g z) (g z) ≠ 0 ∧
    ((matrixMoment compact A (g z)).re : ℂ) = matrixMoment compact A (g z) ∧
    TraceProjectors.projector compact (g z) =
      LinearMap.toMatrix' g.toLinearMap * TraceProjectors.projector compact z *
        LinearMap.toMatrix' g.symm.toLinearMap ∧
    TraceProjectors.centered compact (g z) =
      LinearMap.toMatrix' g.toLinearMap * TraceProjectors.centered compact z *
        LinearMap.toMatrix' g.symm.toLinearMap ∧
    matrixMoment compact A (g z) =
      matrixMoment compact (LinearMap.toMatrix' g.symm.toLinearMap * A *
        LinearMap.toMatrix' g.toLinearMap) z := by
  refine ⟨by rwa [hg], ?_, matrix_projector_covariance compact g hg z,
    matrix_centered_covariance compact g hg z, matrix_moment_covariance compact g hg A z⟩
  rw [matrixMoment_eq_moment]
  exact moment_real (signedForm compact) (signedForm_hermitian compact) (Matrix.toLin' A) hA _

end SignedMatrices

section ActualEvent
open HermitianCycles
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
variable {compact : Bool} {Index : Type*}

theorem event_preserves (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    Preserves (signedForm compact) (LogicTransport.eventEquiv s hs) := by
  intro x y
  simpa only [signedForm_apply] using CarriedTransport.event_pairing s hs x y

/-- The linear lift is the literal existing shared-return event; original
state admission supplies its inverse and signed isometry. -/
theorem actual_event_covariance (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (A : Module.End ℂ Homogeneous) (hA : SkewAdjoint (signedForm compact) A)
    (p : ℙ ℂ Homogeneous) (hp : RayNonNull (signedForm compact) p) :
    RayNonNull (signedForm compact) (rayAction (LogicTransport.eventEquiv s hs) p) ∧
    SkewAdjoint (signedForm compact) ((LogicTransport.eventEquiv s hs).symm.conj A) ∧
    ((rayMoment (signedForm compact) A (rayAction (LogicTransport.eventEquiv s hs) p)).re : ℂ) =
      rayMoment (signedForm compact) A (rayAction (LogicTransport.eventEquiv s hs) p) ∧
    rayProjector (signedForm compact) (rayAction (LogicTransport.eventEquiv s hs) p) =
      (LogicTransport.eventEquiv s hs).conj (rayProjector (signedForm compact) p) ∧
    rayCentered (signedForm compact) (rayAction (LogicTransport.eventEquiv s hs) p) =
      (LogicTransport.eventEquiv s hs).conj (rayCentered (signedForm compact) p) ∧
    rayMoment (signedForm compact) A (rayAction (LogicTransport.eventEquiv s hs) p) =
      rayMoment (signedForm compact) ((LogicTransport.eventEquiv s hs).symm.conj A) p :=
  projective_source_covariance (signedForm compact) (signedForm_hermitian compact)
    (LogicTransport.eventEquiv s hs) (event_preserves s hs) A hA p hp

end ActualEvent
end Concise.ProjectorCovarianceDraft
