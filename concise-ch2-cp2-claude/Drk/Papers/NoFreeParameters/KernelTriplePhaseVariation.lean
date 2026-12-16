import Drk.Papers.NoFreeParameters.KernelTriplePhase
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
A first-variation form of the gauge-independent kernel-triple obstruction.
If the square of a weighted ordinary-or-conjugating scalar transport fixes
the first two labels and reverses a third label curve, its normalized triple
is even in that parameter. Its imaginary first derivative at zero must vanish.

Only a single scalar curve and its derivative are needed; no complete kernel
formula, finite nonreal probe, complex geometric label type, or limit/derivative
interchange is assumed. The final theorem may identify that scalar curve with
a separately calculated actual readout by pointwise equality. The transport,
curve reversal, and nonzero derivative are still explicit construction inputs.
-/

noncomputable section
namespace Drk.FPL.KernelTriplePhaseVariation

open KernelTriplePhase

variable {X : Type*}

/-- A differentiable even real readout has zero first variation at the
symmetry point. This is uniqueness of two derivatives of the SAME function. -/
-- Review role: BRIDGE | KernelTriplePhaseVariation.derivative_zero_of_even
theorem derivative_zero_of_even (r : ℝ → ℝ) (ω : ℝ)
    (heven : ∀ t, r (-t) = r t) (hderiv : HasDerivAt r ω 0) : ω = 0 := by
  have hn : HasDerivAt (fun t : ℝ => r (-t)) (-ω) 0 := by
    simpa only [Function.comp_def, mul_neg_one] using
      hderiv.comp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) (by simp)
  have heq : (fun t : ℝ => r (-t)) = r := funext heven
  rw [heq] at hn
  have h := hderiv.unique hn
  linarith

/-- The normalized triple is even when the square of either scalar
transport category reverses the tested curve and fixes its two other labels. -/
-- Review role: MAIN | KernelTriplePhaseVariation.normalized_curve_even
theorem normalized_curve_even (K : X → X → ℂ) (f : X → X) (a : X → ℂ)
    (ha : ∀ x, a x ≠ 0)
    (htransport : (∀ x y, K (f x) (f y) = a x * star (a y) * K x y) ∨
      (∀ x y, K (f x) (f y) = a x * star (a y) * star (K x y)))
    (x y : X) (curve : ℝ → X)
    (hfx : f (f x) = x) (hfy : f (f y) = y)
    (hcurve : ∀ t, f (f (curve t)) = curve (-t)) :
    ∀ t, normalizedTriple K x y (curve (-t)) = normalizedTriple K x y (curve t) := by
  intro t
  have h := normalized_square_of_semilinear K f a ha htransport x y (curve t)
  rwa [hfx, hfy, hcurve] at h

/-- The imaginary phase derivative must vanish for that SAME kernel
triple curve. No differentiation of presentation stages occurs. -/
-- Review role: MAIN | KernelTriplePhaseVariation.imaginary_derivative_zero
theorem imaginary_derivative_zero (K : X → X → ℂ) (f : X → X) (a : X → ℂ)
    (ha : ∀ x, a x ≠ 0)
    (htransport : (∀ x y, K (f x) (f y) = a x * star (a y) * K x y) ∨
      (∀ x y, K (f x) (f y) = a x * star (a y) * star (K x y)))
    (x y : X) (curve : ℝ → X)
    (hfx : f (f x) = x) (hfy : f (f y) = y)
    (hcurve : ∀ t, f (f (curve t)) = curve (-t))
    (ω : ℝ) (hderiv : HasDerivAt (fun t => (normalizedTriple K x y (curve t)).im) ω 0) :
    ω = 0 := by
  apply derivative_zero_of_even _ ω _ hderiv
  intro t
  exact congrArg Complex.im
    (normalized_curve_even K f a ha htransport x y curve hfx hfy hcurve t)

/-- A nonzero first variation contradicts the square transport/reversal
identities, without selecting a finite nonreal evaluation point. -/
-- Review role: MAIN | KernelTriplePhaseVariation.no_nonzero_variation
theorem no_nonzero_variation (K : X → X → ℂ) (f : X → X) (a : X → ℂ)
    (ha : ∀ x, a x ≠ 0)
    (htransport : (∀ x y, K (f x) (f y) = a x * star (a y) * K x y) ∨
      (∀ x y, K (f x) (f y) = a x * star (a y) * star (K x y)))
    (x y : X) (curve : ℝ → X)
    (hfx : f (f x) = x) (hfy : f (f y) = y)
    (hcurve : ∀ t, f (f (curve t)) = curve (-t))
    (ω : ℝ) (hderiv : HasDerivAt (fun t => (normalizedTriple K x y (curve t)).im) ω 0)
    (hω : ω ≠ 0) : False :=
  hω (imaginary_derivative_zero K f a ha htransport x y curve hfx hfy hcurve ω hderiv)

/-- It suffices to identify the one scalar triple curve with the actual
readout before differentiating. The actual readout can come from a realized
presentation, but no identification of a different candidate is implicit here. -/
-- Review role: MAIN | KernelTriplePhaseVariation.no_nonzero_identified_variation
theorem no_nonzero_identified_variation (K : X → X → ℂ) (f : X → X) (a : X → ℂ)
    (ha : ∀ x, a x ≠ 0)
    (htransport : (∀ x y, K (f x) (f y) = a x * star (a y) * K x y) ∨
      (∀ x y, K (f x) (f y) = a x * star (a y) * star (K x y)))
    (x y : X) (curve : ℝ → X)
    (hfx : f (f x) = x) (hfy : f (f y) = y)
    (hcurve : ∀ t, f (f (curve t)) = curve (-t))
    (readout : ℝ → ℝ)
    (hidentify : ∀ t, (normalizedTriple K x y (curve t)).im = readout t)
    (ω : ℝ) (hderiv : HasDerivAt readout ω 0) (hω : ω ≠ 0) : False := by
  apply no_nonzero_variation K f a ha htransport x y curve hfx hfy hcurve ω _ hω
  have heq : (fun t => (normalizedTriple K x y (curve t)).im) = readout := funext hidentify
  rw [heq]
  exact hderiv

end Drk.FPL.KernelTriplePhaseVariation
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
