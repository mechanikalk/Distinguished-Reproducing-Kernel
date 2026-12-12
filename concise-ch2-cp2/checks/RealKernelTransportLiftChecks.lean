import Drk.Papers.NoFreeParameters.RealKernelTransportLift

set_option backward.isDefEq.respectTransparency false
open Drk.FPL Matrix KernelJetCarrier RealKernelTransportLift Filter Topology

-- Real-linear input in dimension three on BOTH signed branches. The
-- complex-unitary matrix is obtained from local kernel preservation.
example (compact : Bool) :
    ∃! M : Matrix (Fin 3) (Fin 3) ℂ,
      M.conjTranspose * M = 1 ∧ ∀ z, M.mulVec z = -z := by
  apply exists_unique_unitary_of_real_local_return compact 4 (by decide)
    (LinearEquiv.neg ℝ)
  exact Eventually.of_forall fun z => Eventually.of_forall fun w => by
    simp [kernel, overlap]

-- The real chart and candidate transport are both nontrivial negations;
-- their source-side intertwiner is CONSTRUCTED rather than supplied.
example (compact : Bool) :
    ∃! M : Matrix (Fin 3) (Fin 3) ℂ, M.conjTranspose * M = 1 ∧
      ∀ z, -(M.mulVec z) = z := by
  simpa using exists_unique_unitary_lift compact 4 (by decide)
    (LinearEquiv.neg ℝ : (Fin 3 → ℂ) ≃ₗ[ℝ] (Fin 3 → ℂ))
    (kernel compact 4) (by intro z w; simp [kernel, overlap])
    (LinearEquiv.neg ℝ) (by intro z w; simp [kernel, overlap])

-- The recovered matrix columns are precisely the images of coordinate
-- probes. This records the actual matrix reconstruction formula.
example {n : Type*} [Fintype n] [DecidableEq n]
    (U : (n → ℂ) ≃ₗ[ℝ] (n → ℂ))
    (hpair : ∀ z w, overlap (U z) (U w) = overlap z w) (i j : n) :
    LinearMap.toMatrix' (complexMap U hpair) i j = U (Pi.single j 1) i := rfl

-- Real-linear conjugation cannot preserve the same complex scalar kernel,
-- even locally. Preserving its real metric would not suffice for the lift.
example (compact : Bool) :
    let U : (Fin 1 → ℂ) ≃ₗ[ℝ] (Fin 1 → ℂ) :=
      LinearEquiv.piCongrRight (fun _ => Complex.conjAe.toLinearEquiv)
    ¬ (∀ᶠ z in 𝓝 (0 : Fin 1 → ℂ), ∀ᶠ w in 𝓝 (0 : Fin 1 → ℂ),
      kernel compact 3 (U z) (U w) = kernel compact 3 z w) := by
  intro U h
  have hi := map_complex_smul_of_overlap U
    (overlap_of_real_local_return compact 3 (by decide) U h)
    Complex.I (fun _ => 1)
  have hc := congrArg (fun v : Fin 1 → ℂ => (v 0).im) hi
  norm_num [U, LinearEquiv.piCongrRight_apply, AlgEquiv.coe_toLinearEquiv,
    Complex.conjAe_coe] at hc

#print axioms overlap_of_real_local_return
#print axioms map_complex_smul_of_overlap
#print axioms exists_unique_unitary_of_real_local_return
#print axioms pullback_intertwining
#print axioms exists_unique_unitary_lift
