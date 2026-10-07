import SelbergZeta.QuotientWeakLaplacian
import SelbergZeta.QuotientSmoothCoreCoordinates

/-! The local equation forced by the global variational equation. Compact
real tests inside an open disjoint-translate domain are periodized into the
actual quotient energy space. The test gradient and weak integration by parts
are proved, rather than supplied as hypotheses. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane
open scoped ContDiff InnerProductSpace

namespace SelbergZeta

variable {G : Type*} [Group G] [MulAction G ℍ] [ProperlyDiscontinuousSMul G ℍ]
  (ha : ∀ g : G, ContDiffOn ℝ ∞ (fun w : ℂ ↦ (g • ofComplex w : ℍ).coe)
    {w : ℂ | 0 < w.im})
  {D : Set ℍ} (hD : IsOpen D)
  (hdisj : ∀ g : G, g ≠ 1 → Disjoint ((g • ·) '' D) D)

def quotientPeriodizedRealTest (φ : hyperbolicSobolevTest D) :
    quotientSmoothCore (G := G) D := by
  let f : ℂ → ℂ := fun w ↦ (φ.1 w : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp φ.2.1
  have hc : HasCompactSupport f := φ.2.2.1.comp_left Complex.ofReal_zero
  have hs : tsupport f ⊆ UpperHalfPlane.coe '' D :=
    (tsupport_comp_subset Complex.ofReal_zero _).trans φ.2.2.2
  exact ⟨smoothAutomorphicPeriodization (G := G) f,
    smoothAutomorphicPeriodization_contDiff ha hf hc (hs.trans (image_subset_range _ _)),
    smoothAutomorphicPeriodization_memLp ha hD hdisj hf hc hs,
    smoothAutomorphicPeriodization_frame_memLp hD hdisj hf hc hs 1,
    smoothAutomorphicPeriodization_frame_memLp hD hdisj hf hc hs Complex.I⟩

omit [ProperlyDiscontinuousSMul G ℍ] in
def hyperbolicSobolevTest_derivative (φ : hyperbolicSobolevTest D) (e : ℂ) :
    hyperbolicSobolevTest D :=
  ⟨fun w ↦ fderiv ℝ φ.1 w e,
    (φ.2.1.fderiv_right (by simp)).clm_apply contDiff_const,
    φ.2.2.1.fderiv_apply ℝ e,
    (tsupport_fderiv_apply_subset ℝ e).trans φ.2.2.2⟩

omit [ProperlyDiscontinuousSMul G ℍ] in
def hyperbolicRealTestL2 (φ : hyperbolicSobolevTest D) : Lp ℂ 2 (volume.restrict D) :=
  (hyperbolicTest_memLp φ.2.1.continuous φ.2.2.1
    (φ.2.2.2.trans (image_subset_range _ _))).toLp (fun z : ℍ ↦ (φ.1 (z : ℂ) : ℂ))

omit [ProperlyDiscontinuousSMul G ℍ] in
def hyperbolicLaplacianTestL2 (φ : hyperbolicSobolevTest D) : Lp ℂ 2 (volume.restrict D) :=
  hyperbolicValueTestL2 (hyperbolicSobolevTest_derivative φ 1) 1 +
    hyperbolicValueTestL2 (hyperbolicSobolevTest_derivative φ Complex.I) Complex.I

theorem quotientPeriodizedRealTest_value (φ : hyperbolicSobolevTest D) :
    automorphicPullback (G := G) volume D
      (quotientSobolevInclusion (G := G) D
        (quotientSmoothCoreInclusion (G := G) D (quotientPeriodizedRealTest ha hD hdisj φ))) =
      hyperbolicRealTestL2 φ := by
  apply Lp.ext
  have he := quotientSmoothCore_value_ae D (quotientPeriodizedRealTest ha hD hdisj φ)
  have ht : hyperbolicRealTestL2 φ =ᵐ[volume.restrict D]
      fun z : ℍ ↦ (φ.1 (z : ℂ) : ℂ) := MemLp.coeFn_toLp _
  filter_upwards [he, ht, ae_restrict_mem hD.measurableSet] with z hz ht hzD
  change _ = _ at hz
  rw [ht]
  exact hz.trans (smoothAutomorphicPeriodization_eq hdisj
    ((tsupport_comp_subset Complex.ofReal_zero φ.1).trans φ.2.2.2) hzD)

theorem quotientPeriodizedRealTest_gradient (φ : hyperbolicSobolevTest D) (i : Fin 2) :
    quotientEnergyGradientComponent (G := G) D i
      (quotientSmoothCoreInclusion (G := G) D (quotientPeriodizedRealTest ha hD hdisj φ)).1 =
      hyperbolicGradientTestL2 (hyperbolicSobolevTest_derivative φ (quotientFrameAxis i)) := by
  apply Lp.ext
  have he := quotientSmoothCore_gradient_ae D (quotientPeriodizedRealTest ha hD hdisj φ) i
  have ht : hyperbolicGradientTestL2 (hyperbolicSobolevTest_derivative φ (quotientFrameAxis i))
      =ᵐ[volume.restrict D] fun z : ℍ ↦
        ((z.im * fderiv ℝ φ.1 (z : ℂ) (quotientFrameAxis i) : ℝ) : ℂ) := MemLp.coeFn_toLp _
  filter_upwards [he, ht, ae_restrict_mem hD.measurableSet] with z hz ht hzD
  rw [hz, ht]
  change z.im • fderiv ℝ (quotientLiftCoordinates
    (smoothAutomorphicPeriodization (G := G) (fun w ↦ (φ.1 w : ℂ)))) (z : ℂ) _ = _
  rw [smoothAutomorphicPeriodization_fderiv (G := G) (f := fun w ↦ (φ.1 w : ℂ)) hD hdisj
    ((tsupport_comp_subset Complex.ofReal_zero φ.1).trans φ.2.2.2) hzD]
  have hd := Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ)
    (φ.2.1.differentiable (by simp) (z : ℂ)).hasFDerivAt
  have heq : fderiv ℝ (fun w ↦ (φ.1 w : ℂ)) (z : ℂ) =
      Complex.ofRealCLM.comp (fderiv ℝ φ.1 (z : ℂ)) := by
    simpa only [Function.comp_def] using hd.fderiv
  rw [heq]
  simp [ContinuousLinearMap.comp_apply, Complex.real_smul]

/-- Integration by parts against a periodized compact test is valid for
every element of the completed energy space. -/
theorem quotientPeriodizedRealTest_green (φ : hyperbolicSobolevTest D)
    (u : quotientSobolev (G := G) D) :
    quotientDirichletForm D
      (quotientSmoothCoreInclusion (G := G) D (quotientPeriodizedRealTest ha hD hdisj φ)) u +
      inner ℂ (hyperbolicLaplacianTestL2 φ)
        (automorphicPullback (G := G) volume D (quotientSobolevInclusion (G := G) D u)) = 0 := by
  have h₀ := quotientSobolev_weakDerivative hD.measurableSet u
    (hyperbolicSobolevTest_derivative φ 1) 0
  have h₁ := quotientSobolev_weakDerivative hD.measurableSet u
    (hyperbolicSobolevTest_derivative φ Complex.I) 1
  change inner ℂ (hyperbolicGradientTestL2 (hyperbolicSobolevTest_derivative φ 1)) u.1.snd.fst +
    inner ℂ (hyperbolicValueTestL2 (hyperbolicSobolevTest_derivative φ 1) 1)
      (automorphicPullback (G := G) volume D (quotientSobolevInclusion (G := G) D u)) = 0 at h₀
  change inner ℂ (hyperbolicGradientTestL2 (hyperbolicSobolevTest_derivative φ Complex.I)) u.1.snd.snd +
    inner ℂ (hyperbolicValueTestL2 (hyperbolicSobolevTest_derivative φ Complex.I) Complex.I)
      (automorphicPullback (G := G) volume D (quotientSobolevInclusion (G := G) D u)) = 0 at h₁
  unfold quotientDirichletForm
  rw [WithLp.prod_inner_apply]
  have hx := quotientPeriodizedRealTest_gradient ha hD hdisj φ 0
  have hy := quotientPeriodizedRealTest_gradient ha hD hdisj φ 1
  change (quotientSobolevGradient (G := G) D
    (quotientSmoothCoreInclusion (G := G) D (quotientPeriodizedRealTest ha hD hdisj φ))).ofLp.1 =
      hyperbolicGradientTestL2 (hyperbolicSobolevTest_derivative φ 1) at hx
  change (quotientSobolevGradient (G := G) D
    (quotientSmoothCoreInclusion (G := G) D (quotientPeriodizedRealTest ha hD hdisj φ))).ofLp.2 =
      hyperbolicGradientTestL2 (hyperbolicSobolevTest_derivative φ Complex.I) at hy
  change inner ℂ _ u.1.snd.fst + inner ℂ _ u.1.snd.snd + _ = 0
  rw [hx, hy, hyperbolicLaplacianTestL2, inner_add_left]
  linear_combination h₀ + h₁

include ha hD hdisj in
/-- The global weak Dirichlet equation implies the local hyperbolic PDE
on every compact real test supported inside the domain. -/
theorem quotientVariational_local_test_equation
    (u : quotientSobolev (G := G) D) (f : Lp ℂ 2 (orbitMeasure (G := G) volume D))
    (hu : ∀ v : quotientSobolev (G := G) D,
      quotientDirichletForm D u v = inner ℂ f (quotientSobolevInclusion (G := G) D v))
    (φ : hyperbolicSobolevTest D) :
    inner ℂ (hyperbolicLaplacianTestL2 φ)
        (automorphicPullback (G := G) volume D (quotientSobolevInclusion (G := G) D u)) =
      - inner ℂ (hyperbolicRealTestL2 φ) (automorphicPullback (G := G) volume D f) := by
  let v := quotientSmoothCoreInclusion (G := G) D (quotientPeriodizedRealTest ha hD hdisj φ)
  have he := congrArg (starRingEnd ℂ) (hu v)
  simp only [quotientDirichletForm, inner_conj_symm] at he
  have hv := quotientPeriodizedRealTest_green ha hD hdisj φ u
  change quotientDirichletForm D v u + _ = 0 at hv
  have hp : quotientDirichletForm D v u =
      inner ℂ (hyperbolicRealTestL2 φ) (automorphicPullback (G := G) volume D f) := by
    rw [← quotientPeriodizedRealTest_value ha hD hdisj φ, automorphicPullback_inner]
    exact he
  rw [hp] at hv
  exact eq_neg_of_add_eq_zero_right hv

end SelbergZeta
