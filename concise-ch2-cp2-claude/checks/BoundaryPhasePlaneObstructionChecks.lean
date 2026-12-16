import Drk.Papers.NoFreeParameters.BoundaryPhasePlaneObstruction

set_option backward.isDefEq.respectTransparency false
open Drk.FPL BoundaryPhasePlaneObstruction BoundaryInvariantLine

example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (H : Submodule ℝ E) (H' : Submodule ℝ F)
    (hhorizontal : H.map U.toLinearEquiv.toLinearMap = H') :
    H.orthogonal.map U.toLinearEquiv.toLinearMap = H'.orthogonal :=
  metric_normal_transport U H H' hhorizontal

example {G V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : G → V ≃ₗ[ℝ] V) (v : V) :
    Invariant (normalAction ρ) (phasePlane v) ↔ Invariant ρ (Submodule.span ℝ {v}) :=
  phasePlane_invariant_iff ρ v

example {v : QuaternionicBoundaryObstruction.Vertical} (hv : v ≠ 0) :
    ¬ Invariant (normalAction QuaternionicBoundaryObstruction.unitQuaternionRotations)
      (phasePlane v) := quaternionic_phasePlane_obstruction hv

example {v : OctonionicBoundaryObstruction.Vertical} (hv : v ≠ 0) :
    ¬ Invariant (normalAction OctonionicBoundaryObstruction.verticalSymmetry)
      (phasePlane v) := octonionic_phasePlane_obstruction hv

#print axioms mem_phasePlane
#print axioms metric_normal_transport
#print axioms normalAction_fixes_radial
#print axioms phasePlane_invariant_iff
#print axioms no_invariant_phasePlane
#print axioms quaternionic_phasePlane_obstruction
#print axioms octonionic_phasePlane_obstruction
#print axioms descended_phasePlane_excluded
