import Drk.Papers.NoFreeParameters.CayleyPairReturn
import Drk.Papers.NoFreeParameters.PresentationDecodedRank

/-!
Calculate carrier confinement for the same Cayley label action and its evaluated
section limits. The event displacement lands in the active projection, whereas
input variations of the complete successor retain their complementary part.
These identities concern every label, not an independently appended example.
They do not assert admission of a larger carrier or replace the actual
whole-state derivative by an event-parameter derivative.
-/

noncomputable section
namespace Drk.FPL.CayleyCarrierConfinement

open Matrix CayleyPairReturn PolynomialReturnAudit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complementary projection is retained by the calculated Cayley event. -/
-- Review role: BRIDGE | CayleyCarrierConfinement.complement_mul_cayley
theorem complement_mul_cayley (Q P : Matrix n n ℂ) (h : RotationBlock Q P) (t : ℝ) :
    (1 - P) * cayleyReturn Q t = 1 - P := by
  rw [cayley_eq_sector Q P h]
  simp [sectorReturn, mul_add, mul_smul_comm, sub_mul, mul_sub,
    h.projection, h.left]
  module

/-- The same identity holds on the right, for the full carrier action. -/
-- Review role: BRIDGE | CayleyCarrierConfinement.cayley_mul_complement
theorem cayley_mul_complement (Q P : Matrix n n ℂ) (h : RotationBlock Q P) (t : ℝ) :
    cayleyReturn Q t * (1 - P) = 1 - P := by
  rw [cayley_eq_sector Q P h]
  simp [sectorReturn, add_mul, smul_mul_assoc, sub_mul, mul_sub,
    h.projection, h.right]

/-- This is an identity for every input label in the actual Cayley formula. -/
-- Review role: BRIDGE | CayleyCarrierConfinement.complement_of_return
theorem complement_of_return (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (t : ℝ) (w : n → ℂ) :
    (1 - P).mulVec ((cayleyReturn Q t).mulVec w) = (1 - P).mulVec w := by
  rw [mulVec_mulVec, complement_mul_cayley Q P h]

private theorem complement_zero_iff (P : Matrix n n ℂ) (w : n → ℂ) :
    (1 - P).mulVec w = 0 ↔ P.mulVec w = w := by
  rw [sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-- The output belongs to the active carrier exactly when its input does. -/
-- Review role: BRIDGE | CayleyCarrierConfinement.return_active_iff
theorem return_active_iff (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (t : ℝ) (w : n → ℂ) :
    P.mulVec ((cayleyReturn Q t).mulVec w) = (cayleyReturn Q t).mulVec w ↔
      P.mulVec w = w := by
  rw [← complement_zero_iff, complement_of_return Q P h, complement_zero_iff]

/-- Motion during an event is confined to the active carrier. This is not
confinement of the derivative with respect to the entire input. -/
-- Review role: BRIDGE | CayleyCarrierConfinement.event_displacement_active
theorem event_displacement_active (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (t : ℝ) (w : n → ℂ) :
    P.mulVec ((cayleyReturn Q t).mulVec w - w) = (cayleyReturn Q t).mulVec w - w := by
  apply (complement_zero_iff P _).mp
  rw [mulVec_sub, complement_of_return Q P h, sub_self]

/-- The exact input increment preserves its entire complementary component. -/
-- Review role: BRIDGE | CayleyCarrierConfinement.input_increment_complement
theorem input_increment_complement (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (t : ℝ) (z v : n → ℂ) :
    (1 - P).mulVec ((cayleyReturn Q t).mulVec (z + v) -
      (cayleyReturn Q t).mulVec z) = (1 - P).mulVec v := by
  rw [mulVec_add, add_sub_cancel_left, complement_of_return Q P h]

/-- The actual-action confinement obligation does not follow from event
displacement confinement: here it is equivalent to confinement of the input. -/
-- Review role: BRIDGE | CayleyCarrierConfinement.input_increment_active_iff
theorem input_increment_active_iff (Q P : Matrix n n ℂ) (h : RotationBlock Q P)
    (t : ℝ) (z v : n → ℂ) :
    P.mulVec ((cayleyReturn Q t).mulVec (z + v) - (cayleyReturn Q t).mulVec z) =
      (cayleyReturn Q t).mulVec (z + v) - (cayleyReturn Q t).mulVec z ↔
      P.mulVec v = v := by
  rw [← complement_zero_iff, input_increment_complement Q P h, complement_zero_iff]

end Drk.FPL.CayleyCarrierConfinement

namespace Drk.FPL.CayleyCarrierConfinement

open Matrix CayleyPairReturn PolynomialReturnAudit KernelJetCarrier
open KernelSectionTransport SectionPresentationTransport Filter Topology

/-- The produced-section limit carries the same complementary label data.
The limit section is identified first; no derivative is passed through a limit. -/
-- Review role: BRIDGE | CayleyCarrierConfinement.evaluated_limit_complement
theorem evaluated_limit_complement {n : ℕ} {I : Type*} (l : Filter I) [NeBot l]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (Q P : Matrix (Fin n) (Fin n) ℂ) (h : RotationBlock Q P) (t : ℝ)
    (w : Fin n → ℂ) (e : I → Expansion compact p (kernelSection compact p w))
    (f : (Fin n → ℂ) → ℂ)
    (hlim : Tendsto (fun j => evaluate compact p (cayleyReturn Q t)
      (kernelSection compact p w) (e j)) l (𝓝 f)) :
    (1 - P).mulVec (SectionFrameReconstruction.labelFromSection p f) =
      (1 - P).mulVec w := by
  rw [PresentationDecodedRank.label_of_evaluation_limit l compact p hp
    (cayleyReturn Q t) w e f hlim]
  exact complement_of_return Q P h t w

/-- Decoding the complete evaluated limit cannot silently remove a label
outside the generated projection. This still does not assert its admission. -/
-- Review role: BRIDGE | CayleyCarrierConfinement.evaluated_limit_active_iff
theorem evaluated_limit_active_iff {n : ℕ} {I : Type*} (l : Filter I) [NeBot l]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (Q P : Matrix (Fin n) (Fin n) ℂ) (h : RotationBlock Q P) (t : ℝ)
    (w : Fin n → ℂ) (e : I → Expansion compact p (kernelSection compact p w))
    (f : (Fin n → ℂ) → ℂ)
    (hlim : Tendsto (fun j => evaluate compact p (cayleyReturn Q t)
      (kernelSection compact p w) (e j)) l (𝓝 f)) :
    P.mulVec (SectionFrameReconstruction.labelFromSection p f) =
      SectionFrameReconstruction.labelFromSection p f ↔ P.mulVec w = w := by
  rw [← complement_zero_iff, evaluated_limit_complement l compact p hp Q P h t w e f hlim,
    complement_zero_iff]

end Drk.FPL.CayleyCarrierConfinement
