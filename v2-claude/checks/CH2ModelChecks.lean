import Drk.Papers.NoFreeParameters

/-! The proof worked backwards: `CH²` in its centered chart satisfies the
clauses. These examples exercise the model at radius 1/2. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL Drk.FPL.CH2Model KernelBoundaryResponse

private theorem half_ne : (1 / 2 : ℝ) ≠ 0 := by norm_num

example : r (1 / 2) ≠ 0 := r_ne_zero half_ne
example : Module.finrank ℂ (horizontal (center 1 (1 / 2))) = 1 := count half_ne
example (t : ℝ) (z w : H) : kernel 2 (geometricFlow 1 t z) (geometricFlow 1 t w) = kernel 2 z w :=
  c2_phase 1 t z w
example : NormedSpace.exp ((Real.pi / 1) • geometricGenerator (H := H) 1) + 1 = 0 :=
  euler one_pos
example : Classification.TwoPointHomogeneousOn (Set.univ : Set (H ≃ₗᵢ[ℂ] H))
    (center 1 (1 / 2)) (horizontal (center 1 (1 / 2))) := c6 half_ne
example : horizontal (center 1 (1 / 2)) = Submodule.span ℂ {seed 0} := c7 half_ne
example : Module.finrank ℂ H = 2 := dimension half_ne
example : Submodule.span ℂ {center 1 (1 / 2)} ⊓ horizontal (center 1 (1 / 2)) = ⊥ :=
  vertical_meets_horizontal half_ne
example (u : Chart 2) (hu : u ≠ 0) : horizontal (center 2 (1 / 2)) ≠ Submodule.span ℂ {u} :=
  ch3_fails_c7 half_ne hu
example (z w : Chart 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (∫ ζ in BallReproduction.ball,
        BallReproduction.kernel (z 0, z 1) ζ * BallReproduction.kernel ζ (w 0, w 1)) =
      ((Real.pi ^ 2 / 2 : ℝ) : ℂ) * kernel 2 z w := c4 hz hw
example (κ : ℝ) (hκ : κ ≠ 0) (v : H) : balancedFlow κ (Real.pi / κ) v = -v :=
  balanced_half_return hκ v
example (κ t : ℝ) (z w : H) : kernel 2 (balancedFlow κ t z) (balancedFlow κ t w) = kernel 2 z w :=
  c2_balanced κ t z w
example (κ : ℝ) : LinearMap.trace ℂ H (balanced κ) = 0 := balanced_trace κ half_ne
example (κ : ℝ) :
    LinearMap.trace ℂ H ((geometricGenerator (H := H) κ : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      2 * ((κ : ℂ) * Complex.I) := geometricGenerator_trace κ half_ne

#print axioms r_ne_zero
#print axioms count
#print axioms c2_phase
#print axioms c2_isometry
#print axioms generator_square
#print axioms euler
#print axioms diagIso_fixes_center
#print axioms c6
#print axioms natural
#print axioms c7
#print axioms transport_factors
#print axioms dimension
#print axioms c5_vertical_line
#print axioms vertical_meets_horizontal
#print axioms ch3_fails_c7
#print axioms kernel_eq_ball_kernel
#print axioms mem_ball_of_norm_lt
#print axioms c4
#print axioms balanced_center
#print axioms balanced_horizontal
#print axioms balanced_square
#print axioms balanced_trace
#print axioms geometricGenerator_trace
#print axioms balanced_dimension
#print axioms c2_balanced
#print axioms balancedFlow_center
#print axioms balanced_half_return
#print axioms balancedFlow_hasDerivAt_zero
