import Drk.Papers.NoFreeParameters.QuaternionicCompactTransportAudit

/-! The exact compact projective rotation is tested with the comparison
kernel's OWN real feature metric. Gauge changes cannot alter evaluation
nullspaces. No alternative is declared a full reproductive realization. -/

noncomputable section
open Drk.FPL Quaternion QuaternionicCubicMetricAudit QuaternionicCompactTransportAudit
open scoped RealInnerProductSpace QuaternionAlgebra

-- Homogeneous transport preserves the full quaternion-valued pairing and
-- acts on right quaternionic lines, not merely on a selected real slice.
example (v w : Homogeneous) (a : ℍ) :
    star (homogeneousRotation v 0) * homogeneousRotation w 0 +
      star (homogeneousRotation v 1) * homogeneousRotation w 1 =
        star (v 0) * w 0 + star (v 1) * w 1 ∧
    homogeneousRotation (fun i => v i * a) =
      fun i => homogeneousRotation v i * a :=
  ⟨homogeneous_gram v w, homogeneous_right_linear v a⟩

-- The fractional action is calculated from the SAME homogeneous map.
example :
    homogeneousRotation ![1, 0] 1 / homogeneousRotation ![1, 0] 0 = firstMoved ∧
    homogeneousRotation ![1, secondProbe] 1 /
      homogeneousRotation ![1, secondProbe] 0 = secondMoved := by
  rw [affine_rotation, affine_rotation, probe_rotation.1, probe_rotation.2.1]
  exact ⟨rfl, rfl⟩

-- All four labels are interior; the failure is not a pole or chart-boundary artifact.
example : normSq (0 : ℍ) < 1 ∧ normSq secondProbe < 1 ∧
    normSq firstMoved < 1 ∧ normSq secondMoved < 1 := by
  norm_num [secondProbe, firstMoved, secondMoved, Quaternion.normSq_def']

-- Distinct normalized evaluation-projector overlaps, with an exact positive defect.
example : overlap firstMoved secondMoved - overlap 0 secondProbe = (3776 / 53125 : ℝ) := by
  rw [overlap_readings.1, overlap_readings.2]
  norm_num

-- On the real affine line the SAME comparison kernel does pass this test.
-- The nonreal probe above is essential for detecting its compact defect.
example :
    overlap 0 (⟨1 / 2, 0, 0, 0⟩ : ℍ) =
      overlap firstMoved (⟨4 / 3, 0, 0, 0⟩ : ℍ) ∧
    chartRotation (⟨1 / 2, 0, 0, 0⟩ : ℍ) = ⟨4 / 3, 0, 0, 0⟩ := by
  constructor
  · norm_num [overlap, kernel, firstMoved, Quaternion.normSq_def']
  · unfold chartRotation
    rw [show (2 : ℍ) = ⟨2, 0, 0, 0⟩ from rfl]
    apply Quaternion.ext <;>
      norm_num [div_eq_mul_inv, Quaternion.inv_def, Quaternion.normSq_def']

-- Arbitrary nonzero real value gauges at the two evaluations do not help;
-- only injectivity of each value action is used to derive the forbidden fibers.
example (U : Carrier ≃ₗᵢ[ℝ] Carrier) (A B : ℝ ≃ₗ[ℝ] ℝ)
    (hA : ∀ v, evaluation firstMoved (U v) = A (evaluation 0 v))
    (hB : ∀ v, evaluation secondMoved (U v) = B (evaluation secondProbe v)) : False := by
  apply no_real_isometric_two_fiber_transport U
  · intro v
    rw [hA]
    exact ⟨fun h => by rw [h, map_zero], fun h => A.injective (by simpa using h)⟩
  · intro v
    rw [hB]
    exact ⟨fun h => by rw [h, map_zero], fun h => B.injective (by simpa using h)⟩

#print axioms homogeneous_gram
#print axioms homogeneous_right_linear
#print axioms affine_rotation
#print axioms probe_rotation
#print axioms overlap_readings
#print axioms no_real_isometric_two_fiber_transport
