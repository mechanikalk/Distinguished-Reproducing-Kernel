import Drk.Papers.NoFreeParameters.QuaternionicCompactRecentring

/-! Full quaternionic coordinate order, exceptional affine chart pairs,
and uniqueness from an explicit whole-row normalization and value cocycle.
The checks do not identify that cocycle for every hypothetical H/O candidate. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Quaternion MeasureTheory
open Drk.FPL
open QuaternionicCompactRecentring

example (a : ℍ) (v w : Fin 2 → ℍ) :
    homogeneous a v 0 * star (homogeneous a w 0) +
      homogeneous a v 1 * star (homogeneous a w 1) =
        v 0 * star (w 0) + v 1 * star (w 1) := homogeneous_gram a v w

example (a : ℍ) : recentre a a = 0 := recentre_self a

-- Noncommuting labels distinguish the left quotient from a right quotient.
example :
    let a : ℍ := ⟨0, 1 / 2, 0, 0⟩
    let q : ℍ := ⟨0, 0, 1 / 2, 0⟩
    recentre a q = (⟨0, -6 / 17, 10 / 17, 0⟩ : ℍ) ∧
      (q - a) * (denominator a q)⁻¹ = (⟨0, -10 / 17, 6 / 17, 0⟩ : ℍ) := by
  dsimp only
  constructor <;> ext <;>
    norm_num [recentre, denominator, Quaternion.inv_def, Quaternion.normSq_def']

-- The omitted chart pair is real geometric data, not a nonzero denominator.
example : denominator (⟨0, 1 / 2, 0, 0⟩ : ℍ) (⟨0, -2, 0, 0⟩ : ℍ) = 0 := by
  ext <;> norm_num [denominator]

example (a q r : ℍ) (hq : denominator a q ≠ 0) (hr : denominator a r ≠ 0) :
    rho3 (denominator a q) *
        QuaternionicWeightedCubicAudit.kernel (recentre a q) (recentre a r) *
      star (rho3 (denominator a r)) =
        radial a ^ 3 • QuaternionicWeightedCubicAudit.kernel q r :=
  kernel_recentring a q r hq hr

-- The calculated representation has radial weight three and unit weight one.
example : rho3 ((2 : ℝ) : ℍ) = ((8 : ℝ) : ℍ) ∧
    rho3 (⟨0, 1, 0, 0⟩ : ℍ) = (⟨0, 1, 0, 0⟩ : ℍ) := by
  constructor <;> ext <;> norm_num [rho3, Quaternion.normSq_def']

-- All imaginary directions have the same coefficient one; it is not a
-- factor counting the number of quaternionic imaginary axes.
example (h : ℍ) (hh : h.re = 0) :
    HasDerivAt (fun t : ℝ => rho3 (1 + t • h)) h 0 := by
  simpa [hh] using rho3_derivative_at_one h

-- Radial homogeneity gives coefficient three in the same value multiplier.
example : HasDerivAt (fun t : ℝ => rho3 (1 + t • (1 : ℍ))) ((3 : ℝ) : ℍ) 0 := by
  convert rho3_derivative_at_one 1 using 1
  apply Quaternion.ext <;> norm_num

example (K : ℍ → ℍ → ℍ) (hc : ∀q, Continuous (K q))
    (h0 : ∀r, K 0 r = 1)
    (ht : ∀a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
        star (rho3 (denominator a r)) = radial a ^ 3 • K q r) :
    K (⟨0, 1 / 2, 0, 0⟩ : ℍ) (⟨0, -2, 0, 0⟩ : ℍ) = 0 := by
  rw [kernel_eq_of_recentring K hc h0 ht]
  ext <;> norm_num [QuaternionicWeightedCubicAudit.kernel, Quaternion.normSq_def']

-- The same unknown kernel has distinct real and imaginary mixed coefficients.
-- Neither continuity nor a supplied derivative is assumed for K.
example (K : ℍ → ℍ → ℍ) (h0 : ∀r, K 0 r = 1)
    (ht : ∀a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
        star (rho3 (denominator a r)) = radial a ^ 3 • K q r) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => K (s • (1 : ℍ)) (t • (1 : ℍ))) 0)
      ((3 : ℝ) : ℍ) 0 ∧
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
      K (s • QuaternionicGeneratorContraction.iUnit) (t • (1 : ℍ))) 0)
      QuaternionicGeneratorContraction.iUnit 0 := by
  constructor
  · convert mixed_jet_of_recentring K h0 ht 1 1 using 1
    apply Quaternion.ext <;> norm_num
  · simpa [QuaternionicGeneratorContraction.iUnit] using
      mixed_jet_of_recentring K h0 ht QuaternionicGeneratorContraction.iUnit 1

-- The fixed interior probe value is forced by the same two premises.
example (K : ℍ → ℍ → ℍ) (h0 : ∀r, K 0 r = 1)
    (ht : ∀a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
        star (rho3 (denominator a r)) = radial a ^ 3 • K q r) :
    K ((1 / 2 : ℝ) • QuaternionicGeneratorContraction.iUnit) ((1 / 2 : ℝ) • (1 : ℍ)) =
      (⟨17 / 16, 17 / 64, 0, 0⟩ : ℍ) := by
  rw [kernel_on_imaginary_real_rays K h0 ht]
  ext <;> norm_num [QuaternionicWeightedCubicAudit.kernel,
    QuaternionicGeneratorContraction.iUnit, Quaternion.normSq_def']

example (K : ℍ → ℍ → ℍ) (hc : ∀q, Continuous (K q))
    (h0 : ∀r, K 0 r = 1)
    (ht : ∀a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
        star (rho3 (denominator a r)) = radial a ^ 3 • K q r)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (hInt : ∀q r, Integrable (fun x => K q (label x) * K (label x) r) μ)
    (hrep : ∀q r, (∫x, K q (label x) * K (label x) r ∂μ) = K q r) : False :=
  no_reproducing_kernel K hc h0 ht μ label (fun a b => hInt (QuaternionicCubicMeasureObstruction.probe a)
    (QuaternionicCubicMeasureObstruction.probe b))
    (fun a b => hrep (QuaternionicCubicMeasureObstruction.probe a)
      (QuaternionicCubicMeasureObstruction.probe b))

#print axioms Drk.FPL.QuaternionicCompactRecentring.rho3_derivative_at_one
#print axioms Drk.FPL.QuaternionicCompactRecentring.origin_column_derivative_of_recentring
#print axioms Drk.FPL.QuaternionicCompactRecentring.homogeneous_gram
#print axioms Drk.FPL.QuaternionicCompactRecentring.raw_left_linear
#print axioms Drk.FPL.QuaternionicCompactRecentring.recentre_self
#print axioms Drk.FPL.QuaternionicCompactRecentring.raw_affine
#print axioms Drk.FPL.QuaternionicCompactRecentring.pair_recentring
#print axioms Drk.FPL.QuaternionicCompactRecentring.kernel_recentring
#print axioms Drk.FPL.QuaternionicCompactRecentring.kernel_eq_of_recentring_chart
#print axioms Drk.FPL.QuaternionicCompactRecentring.kernel_on_imaginary_real_rays
#print axioms Drk.FPL.QuaternionicCompactRecentring.first_label_derivative_of_recentring
#print axioms Drk.FPL.QuaternionicCompactRecentring.mixed_jet_of_recentring
#print axioms Drk.FPL.QuaternionicCompactRecentring.not_differentiableAt_complexSlice_of_recentring
#print axioms Drk.FPL.QuaternionicCompactRecentring.kernel_eq_of_recentring
#print axioms Drk.FPL.QuaternionicCompactRecentring.no_reproducing_kernel
