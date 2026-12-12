import NativeCompletedSectionSymmetry
import NativeKernelCenterRecovery
import NativeSectionEvaluation

/-! The completed section actions are uniquely determined by their evaluation
laws. The coherent embedding faithfully encodes the actual ball centers, and
certifies the order and noncommutation of the two actions. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeSectionSymmetry
open NativeSectionCauchy
open NativeSectionCompleteness (Converges)
open NativeHyperbolicSectionCarrier (Section BallPoint)
open NativeKernelCenterRecovery (response readCenter probe)
open NativeCompletedDatumBridge (pointEmbed)
open NativeCauchyScalars (star)

/-- A continuous map is determined by its values on the dense finite sections.
Continuity here means preservation of all limits in the energy neighborhoods. -/
theorem extend_unique (f : Section → Section) (hf : PreservesEnergyDifference f)
    (F : CompletedSection → CompletedSection)
    (hd : ∀ a, F (embed a) = embed (f a))
    (hc : ∀ (a : Nat → CompletedSection) x, Converges a x →
      Converges (fun n => F (a n)) (F x)) : F = extend f hf := by
  funext x
  obtain ⟨a,ha⟩ := Quotient.exists_rep x
  rw [← ha]
  have h₁ := hc _ _ (NativeSectionCompleteness.representative_converges a)
  have h₂ := extend_converges f hf (NativeSectionCompleteness.representative_converges a)
  simp only [hd] at h₁
  exact NativeSectionCompleteness.limit_unique h₁ h₂

/-- The evaluation laws alone determine the completed turns.
No additive or continuity hypothesis is needed for uniqueness. -/
theorem turn_unique (F : CompletedSection → CompletedSection)
    (h : ∀ a z, evaluate (F a) (NativeHyperbolicBallSymmetry.turn z) = star (evaluate a z)) :
    F = turn := by
  funext a
  apply NativeSectionCompleteness.evaluate_injective
  funext z
  rw [← NativeHyperbolicBallSymmetry.turn_turnInv z,h,evaluate_turn]

theorem reflect_unique (F : CompletedSection → CompletedSection)
    (h : ∀ a z, evaluate (F a) (NativeHyperbolicBallSymmetry.reflect z) = evaluate a z) :
    F = reflect := by
  funext a
  apply NativeSectionCompleteness.evaluate_injective
  funext z
  rw [← NativeHyperbolicBallSymmetry.reflect_involutive z,h,evaluate_reflect]

theorem coherent_response (z : BallPoint) :
    (fun w => pairing (coherent z) (coherent w)) = response false (pointEmbed z.val) := by
  funext w
  rw [kernel_gram]
  exact NativeCompletedDatumBridge.embed_kernel false z.val w.val

/-- The Gram row evaluated at the eight signed probes returns the embedded center. -/
theorem recover_coherent (z : BallPoint) :
    readCenter false (fun w => pairing (coherent z) (coherent w)) = pointEmbed z.val := by
  rw [coherent_response,NativeKernelCenterRecovery.readCenter_response]

theorem coherent_injective {z w : BallPoint} (h : coherent z = coherent w) : z=w := by
  apply Subtype.ext
  apply NativeCompletedDatumBridge.pointEmbed_injective
  rw [← recover_coherent,← recover_coherent,h]

theorem recover_turn (z : BallPoint) :
    readCenter false (fun w => pairing (turn (coherent z)) (coherent w)) =
      NativeCompletedPointGeometry.quarterTurn.act (pointEmbed z.val) := by
  rw [turn_coherent,recover_coherent]
  exact NativeCompletedDatumBridge.embed_phaseCompanion NativeGaussianRational.one z.val

theorem recover_reflect (z : BallPoint) :
    readCenter false (fun w => pairing (reflect (coherent z)) (coherent w)) =
      NativeCompletedPointGeometry.pointReflect (pointEmbed z.val) := by
  rw [reflect_coherent,recover_coherent]
  exact NativeCompletedDatumBridge.embed_pointReflect z.val

def testCenter : BallPoint := probe true false (1/2) (by grind)

theorem turn_square_moves_center :
    NativeHyperbolicBallSymmetry.turn (NativeHyperbolicBallSymmetry.turn testCenter) ≠ testCenter := by
  intro h
  have h₁ := congrArg (fun z : BallPoint => z.val.1.re) h
  change (NativeDatumPointGeometry.quarterTurn.act
    (NativeDatumPointGeometry.quarterTurn.act testCenter.val)).1.re = testCenter.val.1.re at h₁
  rw [NativeDatumPointGeometry.quarterTurn.square] at h₁
  change -(1/2 : Rat) = 1/2 at h₁
  grind

theorem turn_square_ne_identity : ∃ a, turn (turn a) ≠ a := by
  refine ⟨coherent testCenter,?_⟩
  rw [turn_coherent,turn_coherent]
  exact fun h => turn_square_moves_center (coherent_injective h)

theorem reflect_turn_noncommute : ∃ a, reflect (turn a) ≠ turn (reflect a) := by
  refine ⟨coherent testCenter,?_⟩
  rw [reflect_turn]
  have hr : reflect (coherent testCenter) = coherent testCenter := by
    rw [reflect_coherent]
    apply congrArg coherent
    apply Subtype.ext
    exact Prod.ext rfl NativeGaussianRational.neg_zero
  rw [hr]
  intro h
  have h' := congrArg turn h
  rw [turn_four_returns,turn_coherent,turn_coherent] at h'
  exact turn_square_moves_center (coherent_injective h'.symm)

theorem reflect_ne_identity : ∃ a, reflect a ≠ a := by
  obtain ⟨a,ha⟩ := reflect_turn_noncommute
  by_cases h : reflect a = a
  · rw [h] at ha
    exact ⟨turn a,ha⟩
  · exact ⟨a,h⟩

end Concise.NativeSectionSymmetry
