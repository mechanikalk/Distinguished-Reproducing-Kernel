import Drk.Papers.NoFreeParameters.QuaternionicCompactFrameRestriction

/-! Actual all-sample homogeneous reduction. These checks do not assert that
an arbitrary quaternionic reproductive candidate has this specified kernel. -/
noncomputable section
open Quaternion MeasureTheory
open Drk.FPL.QuaternionicCompactFrameRestriction
open Drk.FPL.QuaternionicCompactNormCubic (frame frameKernel kernel probe)

-- Full quaternionic factors are retained, including a non-real frame factor.
example (p q : Option ℍ) (s : ℍ) :
    frameKernel (frame p) (![0,s] : Fin 2 → ℍ) *
      frameKernel (![0,s] : Fin 2 → ℍ) (frame q) =
      normSq s ^ 3 • (kernel p none * kernel none q) := by
  simpa [pairScale, pairLabel] using frame_product_reduction p q (![0,s] : Fin 2 → ℍ)

-- A zero projected pair has weight zero. No division or omitted sample occurs.
example (p q : Option ℍ) :
    frameKernel (frame p) (0 : Fin 2 → ℍ) *
      frameKernel (0 : Fin 2 → ℍ) (frame q) = 0 := by
  simpa [pairScale, pairLabel] using frame_product_reduction p q (0 : Fin 2 → ℍ)

-- This ambient sample is a nonzero unit frame wholly outside the probe plane.
-- Its contribution against every supported probe is nevertheless exactly zero.
example (p : Option ℍ) :
    ambientKernel (insertFrame (0 : Fin 3) 1 (frame p)) (![0,0,1] : Fin 3 → ℍ) = 0 ∧
      ambientKernel (![0,0,1] : Fin 3 → ℍ) (![0,0,1] : Fin 3 → ℍ) = 1 := by
  constructor
  · rw [(kernel_frame_restriction (0 : Fin 3) 1 (frame p) _).1]
    simp [projectFrame, frameKernel, Drk.FPL.QuaternionicCompactNormCubic.framePair,
      Fin.sum_univ_two]
  · norm_num [ambientKernel, ambientPair, Fin.sum_univ_succ, Quaternion.normSq_def']

-- Changing the unobserved third coordinate changes neither contraction.
example (u : Fin 2 → ℍ) (a b c d : ℍ) :
    ambientKernel (insertFrame (0 : Fin 3) 1 u) ![a,b,c] =
      ambientKernel (insertFrame (0 : Fin 3) 1 u) ![a,b,d] := by
  rw [(kernel_frame_restriction (0 : Fin 3) 1 u _).1,
    (kernel_frame_restriction (0 : Fin 3) 1 u _).1]
  rfl

-- Probe-probe targets are exactly the original full-valued frame kernel.
example (a b : Fin 4) :
    ambientKernel (insertFrame (0 : Fin 5) 4 (frame (probe a)))
      (insertFrame (0 : Fin 5) 4 (frame (probe b))) = kernel (probe a) (probe b) := by
  exact inserted_kernel (0 : Fin 5) 4 (by decide) _ _

-- Noncommuting values still see the full norm-cubic kernel, not its real part.
example :
    ambientKernel (![1,⟨0,1/2,0,0⟩,0] : Fin 3 → ℍ)
      (![1,⟨0,0,1/2,0⟩,0] : Fin 3 → ℍ) = (⟨17/16,0,0,-17/64⟩ : ℍ) := by
  ext <;> norm_num [ambientKernel, ambientPair, Fin.sum_univ_succ, Quaternion.normSq_def']

-- Arbitrary ambient dimension and arbitrary sampling labels use the SAME μ.
example {X : Type*} [MeasurableSpace X] (m : ℕ)
    (μ : Measure X) (sample : X → Fin (m+2) → ℍ)
    (hInt : ∀ u v, Integrable (fun x => ambientKernel u (sample x) * ambientKernel (sample x) v) μ)
    (hrep : ∀ u v, (∫ x, ambientKernel u (sample x) * ambientKernel (sample x) v ∂μ) =
      ambientKernel u v) : False := by
  exact no_ambient_reproduction μ sample 0 1 (by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv)
    (fun a b => hInt _ _) (fun a b => hrep _ _)

-- Arbitrary real gauges preserve the obstruction. Sample gauges can vanish;
-- only the four actual probe values must remain nonzero.
example {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (sample : X → Fin 3 → ℍ) (g : (Fin 3 → ℍ) → ℝ)
    (hg : ∀ a : Fin 4, g (insertFrame (0 : Fin 3) 2 (frame (probe a))) ≠ 0)
    (hInt : ∀ u v, Integrable (fun x =>
      gaugedKernel g u (sample x) * gaugedKernel g (sample x) v) μ)
    (hrep : ∀ u v, (∫ x, gaugedKernel g u (sample x) *
      gaugedKernel g (sample x) v ∂μ) = gaugedKernel g u v) : False := by
  exact no_gauged_ambient_reproduction μ sample 0 2 (by decide) g hg
    (fun a b => hInt _ _) (fun a b => hrep _ _)

#print axioms Drk.FPL.QuaternionicCompactFrameRestriction.pair_factorization
#print axioms Drk.FPL.QuaternionicCompactFrameRestriction.frame_product_reduction
#print axioms Drk.FPL.QuaternionicCompactFrameRestriction.no_two_frame_reproduction
#print axioms Drk.FPL.QuaternionicCompactFrameRestriction.kernel_frame_restriction
#print axioms Drk.FPL.QuaternionicCompactFrameRestriction.inserted_kernel
#print axioms Drk.FPL.QuaternionicCompactFrameRestriction.ambient_product_reduction
#print axioms Drk.FPL.QuaternionicCompactFrameRestriction.no_ambient_reproduction
#print axioms Drk.FPL.QuaternionicCompactFrameRestriction.no_gauged_ambient_reproduction
-- Review setup: SUPPORT | diagnostic examples and axiom reports
