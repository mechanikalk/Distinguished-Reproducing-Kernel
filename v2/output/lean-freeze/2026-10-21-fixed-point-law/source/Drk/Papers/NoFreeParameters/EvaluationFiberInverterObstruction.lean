import Drk.Papers.NoFreeParameters.NormalizedEvaluationFiberTransport
import Drk.Papers.NoFreeParameters.QuaternionicInverterSquare

/-!
A SINGLE real RKHS isometry transporting every evaluation zero fiber already
rules out the calculated H/O inverter roots, when the same scalar kernel has
the literal compact cubic reference restriction. The scalar category follows
from the normalized origin and the local adjoint family; applying the SAME
isometry twice is complex linear in either category. Its calculated kernel
weights cancel at the fixed
normalized origin. No continuous lift, group-representation law, quarter-phase
identification or invariant ten-dimensional subspace is required.

The actual scalar RKHS, its normalized origin, reference kernel restriction
and correspondence of the complete evaluation fibers remain explicit. These
theorems do not supply that identification for all reproductive candidates.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.EvaluationFiberInverterObstruction

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Squaring the same real isometry restores complex orientation, derived
from all evaluation fibers. Fixed-origin normalization then gives exact K. -/
-- Review role: MAIN | EvaluationFiberInverterObstruction.square_exact_kernel
theorem square_exact_kernel (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (e : X ≃ X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (e x) = 0) :
    ∀ x y, RKHS.kernel H (e (e x)) (e (e y)) 1 = RKHS.kernel H x y 1 := by
  have hcat := NormalizedEvaluationFiberTransport.complex_or_conjugate
    o hzero U e e.surjective hfix hnull
  have hc : ∀ c : ℂ, ∀ f, (U.trans U) (c • f) = c • (U.trans U) f := by
    intro c f
    change U (U (c • f)) = c • U (U f)
    rcases hcat with h | h
    · rw [h, h]
    · rw [h, h, star_star]
  exact KernelFiberExactTransport.exact_kernel_of_real_fibers o hzero (U.trans U) hc
    (fun x => e (e x)) (by change e (e o) = o; rw [hfix, hfix])
    (fun x f hf => (hnull (e x) (U f)).mp ((hnull x f).mp hf))

/-- Scalar rigidity is derived without a nonreal-kernel premise. The actual
compact restriction supplies the final contradictory conjugation test. -/
-- Review role: MAIN | EvaluationFiberInverterObstruction.no_conjugating_slice_square
theorem no_conjugating_slice_square (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (e : X ≃ X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (e x) = 0)
    (slice : (Fin 2 → ℂ) → X)
    (hK : ∀ z w, RKHS.kernel H (slice z) (slice w) 1 =
      KernelJetCarrier.kernel true 3 z w)
    (hsquare : ∀ z, e (e (slice z)) = slice (fun i => star (z i))) : False := by
  apply OctonionicCompactPhaseAudit.not_bare_compact_symmetry
  intro z w
  have h := square_exact_kernel o hzero U e hfix hnull (slice z) (slice w)
  simpa only [hsquare, hK] using h

end Drk.FPL.EvaluationFiberInverterObstruction

namespace Drk.FPL.EvaluationFiberInverterObstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- One genuine quaternionic inner automorphism cannot lift with these same
evaluation fibers. A single quaternionic coordinate suffices, including m=1. -/
-- Review role: MAIN | EvaluationFiberInverterObstruction.quaternionic_root_excluded
theorem quaternionic_root_excluded {m : ℕ} (a : Fin m)
    [RKHS ℂ H (QuaternionicBoundaryObstruction.Horizontal m) ℂ]
    (hzero : ∀ x, RKHS.kernel H x 0 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (QuaternionicInverterSquare.inverterRoot m x) = 0)
    (hK : ∀ z w, RKHS.kernel H (QuaternionicInverterSquare.slice a z)
      (QuaternionicInverterSquare.slice a w) 1 = KernelJetCarrier.kernel true 3 z w) :
    False := by
  apply no_conjugating_slice_square 0 hzero U
    (QuaternionicInverterSquare.inverterRoot m).toEquiv
    (map_zero (QuaternionicInverterSquare.inverterRoot m)) hnull
    (QuaternionicInverterSquare.slice a) hK
  intro z
  exact (QuaternionicInverterSquare.root_square _).trans
    (QuaternionicInverterSquare.inverter_slice a z)

/-- The octonionic test uses an actual product-preserving root, not an
associative group structure on unit octonions. -/
-- Review role: MAIN | EvaluationFiberInverterObstruction.octonionic_root_excluded
theorem octonionic_root_excluded [RKHS ℂ H OctonionicBoundaryObstruction.Horizontal ℂ]
    (hzero : ∀ x, RKHS.kernel H x 0 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (OctonionicInverterSquare.inverterRoot x) = 0)
    (hK : ∀ z w, RKHS.kernel H (OctonionicCompactPhaseAudit.slice z)
      (OctonionicCompactPhaseAudit.slice w) 1 = KernelJetCarrier.kernel true 3 z w) :
    False := by
  apply no_conjugating_slice_square 0 hzero U
    OctonionicInverterSquare.inverterRoot.toEquiv
    (map_zero OctonionicInverterSquare.inverterRoot) hnull
    OctonionicCompactPhaseAudit.slice hK
  intro z
  exact (OctonionicInverterSquare.root_square _).trans
    (OctonionicCompactPhaseAudit.inverter_slice z)

end Drk.FPL.EvaluationFiberInverterObstruction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
