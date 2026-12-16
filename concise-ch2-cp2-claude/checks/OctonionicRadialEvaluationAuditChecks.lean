-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.OctonionicRadialEvaluationAudit

noncomputable section
open Drk.FPL OctonionicBoundaryObstruction OctonionicCubicEndpoint
open OctonionicCubicEndpointFiniteObstruction OctonionicEvaluationReproduction
open OctonionicRadialEvaluationAudit

example : Module.finrank ℝ Value = 8 := finrank_euclideanSpace_fin

-- Every value direction survives with the same inverse-cubic diagonal.
example (p : Horizontal) (hp : normSq p < 1) (v : Value) :
    evaluation p ((evaluation p).adjoint v) = ((1 - normSq p)^3)⁻¹ • v :=
  evaluation_diagonal p hp v

-- The normalization is the whole origin row, not only the origin point.
example (p : Horizontal) (v : Value) :
    evaluation 0 ((evaluation p).adjoint v) = v := evaluation_origin p v

-- Reference label symmetry and any linear value transport commute with the
-- actual full operator kernel. This does not identify its full boundary.
example (b : Bool) (S : Value →ₗ[ℝ] Value) (p q : Horizontal) (v : Value) :
    evaluation (horizontalSymmetry b p) ((evaluation (horizontalSymmetry b q)).adjoint (S v)) =
      S (evaluation p ((evaluation q).adjoint v)) := reference_covariance b S p q v

-- Orthogonal half-axis entries already differ: the actual feature kernel
-- gives 1, whereas the literal ordered O endpoint gives 256/289.
example : scalarKernel (probe (some (0, true))) (probe (some (1, true))) = 1 := by
  simp [scalarKernel, pairing, probe, marker, axis, signRadius,
    OctonionicCubicEndpoint.one, gram]

example : (OctonionicCubicEndpoint.kernel (probe (some (0, true)))
    (probe (some (1, true)))).1 = (256/289 : ℝ) := by
  norm_num [signed_axis_pair]

example : (∑ a : Packet, ∑ b : Packet,
    coefficient a * coefficient b * scalarKernel (probe a) (probe b)) = 0 :=
  packet_energy_zero

example : energy = -(11177728 / 975375 : ℝ) := negative_energy

-- Metric return alone also does not rule out this feature model: the same
-- pure-left quarter that fails the literal endpoint returns this kernel.
example (p q : Horizontal) :
    scalarKernel (OctonionicRelativePrimitive.leftGenerator ![1,0,0,0,0,0,0] p)
      (OctonionicRelativePrimitive.leftGenerator ![1,0,0,0,0,0,0] q) = scalarKernel p q := by
  apply scalarKernel_invariant
  intro x
  dsimp [OctonionicRelativePrimitive.leftGenerator, octMul, normSq, cross, gram]
  simp [Fin.sum_univ_succ]
  ring

-- The entire left phase circle is an exact return of this alternative
-- kernel, not merely its single quarter event.
example (t : ℝ) (p q : Horizontal) :
    scalarKernel (OctonionicRelativePrimitive.phaseAction ![1,0,0,0,0,0,0] t p)
      (OctonionicRelativePrimitive.phaseAction ![1,0,0,0,0,0,0] t q) = scalarKernel p q := by
  let L : Horizontal →ₗ[ℝ] Horizontal := Real.cos t • LinearMap.id +
    Real.sin t • OctonionicRelativePrimitive.leftGenerator ![1,0,0,0,0,0,0]
  have hL (x : Horizontal) : L x =
      OctonionicRelativePrimitive.phaseAction ![1,0,0,0,0,0,0] t x := by
    simp [L, OctonionicRelativePrimitive.phaseAction_eq]
  suffices scalarKernel (L p) (L q) = scalarKernel p q by simpa only [hL] using this
  apply scalarKernel_invariant
  intro x
  dsimp [L, OctonionicRelativePrimitive.leftGenerator, octMul, normSq, cross, gram]
  simp only [Fin.sum_univ_succ]
  dsimp
  linear_combination (x.1^2 + x.2 0^2 + x.2 1^2 + x.2 2^2 + x.2 3^2 +
    x.2 4^2 + x.2 5^2 + x.2 6^2) * (Real.sin_sq_add_cos_sq t)

-- This observation is not a full boundary realization: its same left
-- generator cannot have a compatible vertical infinitesimal transport.
example (B : Vertical →ₗ[ℝ] Vertical) :
    ¬ (∀ x y, OctonionicLeftBoundaryDefect.defect ![1,0,0,0,0,0,0] x y = B (beta x y)) := by
  apply OctonionicLeftBoundaryDefect.no_unit_bracket_transport
  norm_num [gram, Fin.sum_univ_succ]

-- One fixed positive sampling rule reproduces the full operator kernel.
-- It is not asserted to be the maintained geometric measure.
open MeasureTheory in
example (p q : Horizontal) :
    Integrable (fun x => operatorKernel p x ∘L operatorKernel x q) samplingMeasure ∧
      (∫ x, operatorKernel p x ∘L operatorKernel x q ∂samplingMeasure) = operatorKernel p q :=
  sampling_reproduction p q

example : (∑ a : Packet, mass a) = 1 := by
  norm_num [mass, Fintype.sum_option]

example (a : Packet) : 0 < mass a := by
  cases a <;> norm_num [mass]

example (a : Packet) : normSq (sample a) < 1 := by
  have ht : Real.sqrt (2/3 : ℝ)^2 = 2/3 := Real.sq_sqrt (by norm_num)
  cases a with
  | none => norm_num [sample, normSq, gram]
  | some a =>
    rcases a with ⟨i,s⟩
    cases s
    · change normSq (marker i (-Real.sqrt (2/3))) < 1
      rw [marker_normSq, neg_sq, ht]
      norm_num
    · change normSq (marker i (Real.sqrt (2/3))) < 1
      rw [marker_normSq, ht]
      norm_num

#print axioms evaluation_adjoint
#print axioms evaluation_contraction
#print axioms evaluation_diagonal
#print axioms evaluation_origin
#print axioms scalarKernel_invariant
#print axioms reference_covariance
#print axioms finite_gram_nonnegative
#print axioms packet_energy_zero

#print axioms sampling_reproduction
