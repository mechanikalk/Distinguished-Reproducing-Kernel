import Drk.Papers.NoFreeParameters.MatrixBallAnchorSymmetry
import Drk.Papers.DistinguishedReproducingKernel.SpecificationSymmetry

/-!
The native matrix-ball obstruction needs only the symmetry of the produced
anchor, not covariance of its entire generator or fixedness of its chosen
second displacement. At E11, the off-diagonal entries of that produced
anchor determine exactly the response of E22. Fixing the produced anchor
therefore kills a kernel-detectable interior direction.

The final adapters keep preservation and uniqueness of the defining
specification explicit. They can consume any actual construction supplying
those facts; they do not infer naturality from deterministic choice alone.
-/

noncomputable section
namespace Drk.FPL.MatrixBallProducedAnchor

open Matrix MatrixBallPairReturnAudit MatrixBallAnchorSymmetry
open scoped ComplexOrder

/-- The produced anchor retains the off-diagonal data of the second
displacement. No condition on that displacement is assumed. -/
-- Review role: BRIDGE | MatrixBallProducedAnchor.pairAction_anchor
theorem pairAction_anchor (v : Tangent) :
    pairAction u v u =
      !![2 * (star (v 0 0) - v 0 0), -(v 0 1); -(v 1 0), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairAction, u, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]
  ring

/-- Fixedness of ONE produced vector already forces the native pair action
to annihilate E22. Neither the second displacement nor the full generator is
assumed to be fixed. -/
-- Review role: MAIN | MatrixBallProducedAnchor.pairAction_e22_zero_of_anchor_fixed
theorem pairAction_e22_zero_of_anchor_fixed (v : Tangent)
    (hfixed : symmetry (pairAction u v u) = pairAction u v u) :
    pairAction u v e22 = 0 := by
  have h01 := congrArg (fun X : Tangent => X 0 1) hfixed
  have h10 := congrArg (fun X : Tangent => X 1 0) hfixed
  rw [pairAction_anchor] at h01 h10
  change -(-(v 0 1)) = -(v 0 1) at h01
  change -(-(v 1 0)) = -(v 1 0) at h10
  rw [neg_neg] at h01 h10
  have hz01 : (2 : ℂ) * v 0 1 = 0 := by linear_combination h01
  have hz10 : (2 : ℂ) * v 1 0 = 0 := by linear_combination h10
  have hv01 : v 0 1 = 0 := (mul_eq_zero.mp hz01).resolve_left (by norm_num)
  have hv10 : v 1 0 = 0 := (mul_eq_zero.mp hz10).resolve_left (by norm_num)
  rw [pairAction_e22]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hv01, hv10]

-- Review role: BRIDGE | MatrixBallProducedAnchor.pairAction_probe_zero_of_anchor_fixed
theorem pairAction_probe_zero_of_anchor_fixed (v : Tangent)
    (hfixed : symmetry (pairAction u v u) = pairAction u v u) :
    pairAction u v probe = 0 := by
  have hscale : pairAction u v probe =
      (1 / 2 : ℂ) • pairAction u v e22 := by
    simp [probe, pairAction, smul_sub]
  rw [hscale, pairAction_e22_zero_of_anchor_fixed v hfixed, smul_zero]

/-- Symmetry of the actual produced anchor conflicts with exact return of
either dual kernel, using the SAME native pair and a strict interior probe. -/
-- Review role: MAIN | MatrixBallProducedAnchor.no_interior_return_of_anchor_fixed
theorem no_interior_return_of_anchor_fixed (compact : Bool) (v : Tangent)
    (hfixed : symmetry (pairAction u v u) = pairAction u v u) :
    ¬ (∀ Z W, ((1 : Tangent) - Z.conjTranspose * Z).PosDef →
      ((1 : Tangent) - W.conjTranspose * W).PosDef →
      kernel compact (pairAction u v Z) (pairAction u v W) = kernel compact Z W) := by
  intro hreturn
  have h := hreturn probe probe probe_interior probe_interior
  rw [pairAction_probe_zero_of_anchor_fixed v hfixed] at h
  cases compact
  · rw [probe_kernel_values.2] at h
    norm_num [kernel] at h
  · rw [probe_kernel_values.1] at h
    norm_num [kernel] at h

/-- A preserved specification with unique anchor output supplies the only
symmetry needed by the native exact-return obstruction. -/
-- Review role: MAIN | MatrixBallProducedAnchor.no_return_of_unique_anchor_specification
theorem no_return_of_unique_anchor_specification {State : Type*}
    (R : State → Tangent → Prop) (stateMap : State → State)
    (hunique : ∀ {s x y}, R s x → R s y → x = y)
    (hpreserves : ∀ {s y}, R s y → R (stateMap s) (symmetry y))
    {s : State} (hinput : stateMap s = s) (compact : Bool) (v : Tangent)
    (hproduced : R s (pairAction u v u)) :
    ¬ (∀ Z W, ((1 : Tangent) - Z.conjTranspose * Z).PosDef →
      ((1 : Tangent) - W.conjTranspose * W).PosDef →
      kernel compact (pairAction u v Z) (pairAction u v W) = kernel compact Z W) := by
  have hfixed := DRK.SpecificationSymmetry.relation_output_fixed R hunique
    stateMap symmetry hpreserves hinput hproduced
  exact no_interior_return_of_anchor_fixed compact v hfixed

/-- Whole-output uniqueness may instead be used before taking the produced
anchor readout. The transport identity is required only of that readout. -/
-- Review role: MAIN | MatrixBallProducedAnchor.no_return_of_unique_output_specification
theorem no_return_of_unique_output_specification {State Output : Type*}
    (R : State → Output → Prop) (stateMap : State → State)
    (outputMap : Output → Output) (anchor : Output → Tangent)
    (hunique : ∀ {s x y}, R s x → R s y → x = y)
    (hpreserves : ∀ {s y}, R s y → R (stateMap s) (outputMap y))
    (hanchor : ∀ y, anchor (outputMap y) = symmetry (anchor y))
    {s : State} {y : Output} (hinput : stateMap s = s) (hy : R s y)
    (compact : Bool) (v : Tangent) (hproduced : anchor y = pairAction u v u) :
    ¬ (∀ Z W, ((1 : Tangent) - Z.conjTranspose * Z).PosDef →
      ((1 : Tangent) - W.conjTranspose * W).PosDef →
      kernel compact (pairAction u v Z) (pairAction u v W) = kernel compact Z W) := by
  have hwhole := DRK.SpecificationSymmetry.relation_output_fixed R hunique
    stateMap outputMap hpreserves hinput hy
  have hfixed := congrArg anchor hwhole
  rw [hanchor, hproduced] at hfixed
  exact no_interior_return_of_anchor_fixed compact v hfixed

end Drk.FPL.MatrixBallProducedAnchor
