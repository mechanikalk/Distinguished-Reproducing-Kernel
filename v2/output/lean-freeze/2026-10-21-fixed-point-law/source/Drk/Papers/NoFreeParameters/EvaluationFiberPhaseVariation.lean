import Drk.Papers.NoFreeParameters.EvaluationFiberInverterObstruction
import Drk.Papers.NoFreeParameters.KernelTriplePhaseVariation

/-!
A single imaginary first variation replaces the entire compact cubic kernel
restriction in the finite-root obstruction. The same real RKHS isometry and
its evaluation-fiber transport calculate exact kernel transport for its square.
If that square fixes one label and reverses a second label curve, the actual
scalar readout is even and its derivative vanishes.

For the canonical signed kernels the contrary derivative is calculated in
arbitrary finite complex dimension and at every positive degree. Only one
unit vector is used, not a two-dimensional complex slice. The final bridge
identifies just this ONE scalar curve near zero. It does not derive the
candidate's scalar RKHS, its evaluation fibers, or this readout identification
from the abstract datum. No presentation limit is differentiated.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.EvaluationFiberPhaseVariation

open Filter Topology KernelJetCarrier

section ActualRKHS
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- The actual kernel readout's imaginary derivative must vanish when the
same finite square fixes its first label and reverses the second label curve. -/
-- Review role: MAIN | EvaluationFiberPhaseVariation.imaginary_derivative_zero
theorem imaginary_derivative_zero (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (e : X ≃ X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (e x) = 0)
    (x : X) (curve : ℝ → X) (hx : e (e x) = x)
    (hcurve : ∀ t, e (e (curve t)) = curve (-t))
    (ω : ℝ) (hderiv : HasDerivAt (fun t => (RKHS.kernel H x (curve t) 1).im) ω 0) :
    ω = 0 := by
  apply KernelTriplePhaseVariation.derivative_zero_of_even _ ω _ hderiv
  intro t
  have h := EvaluationFiberInverterObstruction.square_exact_kernel
    o hzero U e hfix hnull x (curve t)
  rw [hx, hcurve] at h
  exact congrArg Complex.im h

/-- A nonzero derivative of this same readout excludes the putative root
lift, with no supplied scalar category, kernel weight, or continuity of U. -/
-- Review role: MAIN | EvaluationFiberPhaseVariation.no_nonzero_variation
theorem no_nonzero_variation (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (e : X ≃ X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (e x) = 0)
    (x : X) (curve : ℝ → X) (hx : e (e x) = x)
    (hcurve : ∀ t, e (e (curve t)) = curve (-t))
    (ω : ℝ) (hderiv : HasDerivAt (fun t => (RKHS.kernel H x (curve t) 1).im) ω 0)
    (hω : ω ≠ 0) : False :=
  hω (imaginary_derivative_zero o hzero U e hfix hnull x curve hx hcurve ω hderiv)

end ActualRKHS

section CanonicalCalculation
variable {n : Type*} [Fintype n]

/-- Both signs have the SAME nonzero phase jet on one unit direction. Degree
zero is allowed in the identity itself; positivity is needed only to exclude
vanishing. The ambient dimension is unrestricted. -/
-- Review role: MAIN | EvaluationFiberPhaseVariation.canonical_phase_derivative
theorem canonical_phase_derivative (compact : Bool) (p : ℕ) (v : n → ℂ)
    (hv : ∑ i, Complex.normSq (v i) = 1) (r : ℝ) :
    HasDerivAt
      (fun t : ℝ => (kernel compact p ((r : ℂ) • v) (t • (Complex.I • v))).im)
      (-(p : ℝ) * r) 0 := by
  have hv' : overlap v v = 1 := by
    have hself : overlap v v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
      simp [overlap, Complex.normSq_eq_conj_mul_self, mul_comm]
    rw [hself, hv]
    rfl
  have hov : overlap ((r : ℂ) • v) (Complex.I • v) = -(r : ℂ) * Complex.I := by
    calc
      _ = ∑ i, ((r : ℂ) * v i) * (star Complex.I * star (v i)) := by
        simp only [overlap, Pi.smul_apply, smul_eq_mul, star_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ((r : ℂ) * star Complex.I) * overlap v v := by
        rw [overlap, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = -(r : ℂ) * Complex.I := by rw [hv']; simp
  have hd := kernel_first_derivative compact p ((r : ℂ) • v) (Complex.I • v)
  rw [jet, hov] at hd
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  simpa [Function.comp_def, Complex.imCLM_apply, Complex.mul_im] using h

end CanonicalCalculation

section IdentifiedReadout
variable {H X n : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] [Fintype n]
local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- The candidate need only match ONE imaginary scalar readout locally. The
actual signed-kernel derivative then supplies its nonzero first variation,
without a full kernel restriction, a cubic degree, or a Fin 2 premise. -/
-- Review role: MAIN | EvaluationFiberPhaseVariation.no_canonical_variation
theorem no_canonical_variation (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (e : X ≃ X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (e x) = 0)
    (x : X) (curve : ℝ → X) (hx : e (e x) = x)
    (hcurve : ∀ t, e (e (curve t)) = curve (-t))
    (compact : Bool) (p : ℕ) (hp : 0 < p)
    (v : n → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) (r : ℝ) (hr : r ≠ 0)
    (hidentify : ∀ᶠ t in 𝓝 (0 : ℝ), (RKHS.kernel H x (curve t) 1).im =
      (kernel compact p ((r : ℂ) • v) (t • (Complex.I • v))).im) : False := by
  apply no_nonzero_variation o hzero U e hfix hnull x curve hx hcurve (-(p : ℝ) * r)
  · exact (canonical_phase_derivative compact p v hv r).congr_of_eventuallyEq hidentify
  · exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp))) hr

end IdentifiedReadout
end Drk.FPL.EvaluationFiberPhaseVariation
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
