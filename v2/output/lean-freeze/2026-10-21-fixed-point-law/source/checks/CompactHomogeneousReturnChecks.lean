import Drk.Papers.NoFreeParameters.CompactHomogeneousReturn

noncomputable section
open Drk.FPL CompactHomogeneousReturn GlobalReturnSuccessor KernelJetCarrier

-- The original affine chart omits these vectors. The homogeneous kernel
-- remains defined and nonzero on their diagonal.
example : homogeneousKernel (![0, 1, 0] : Homogeneous) ![0, 1, 0] = 1 := by
  norm_num [homogeneousKernel, overlap, Fin.sum_univ_succ]

-- A coherent section labelled at infinity is part of the same cubic carrier.
example (Z : Homogeneous) : homogeneousKernel Z ![0, 1, 0] = (Z 1) ^ 3 := by
  simp [homogeneousKernel, overlap, Fin.sum_univ_succ]

-- Exact return includes the infinity hyperplane; no original-chart condition
-- has been silently reintroduced into the global homogeneous theorem.
example (δ : ℂ) (ν : Fin 2 → ℂ) (hδ : ‖δ‖ = 1)
    (hν : ∑ i, Complex.normSq (ν i) = 1) :
    homogeneousKernel (lift (sharedReturn δ ν) ![0, 1, 0])
      (lift (sharedReturn δ ν) ![0, 0, 1]) =
        homogeneousKernel ![0, 1, 0] ![0, 0, 1] :=
  homogeneousKernel_return δ ν hδ hν _ _

-- The representative law is cubic, so the homogeneous kernel is not falsely
-- advertised as a scalar function on projective equivalence classes.
example :
    homogeneousKernel (![0, 2, 0] : Homogeneous) ![0, 2, 0] = 64 ∧
    homogeneousKernel (![0, 1, 0] : Homogeneous) ![0, 1, 0] = 1 := by
  constructor <;> norm_num [homogeneousKernel, overlap, Fin.sum_univ_succ, map_ofNat]

#print axioms lift_eq_fullCarrier
#print axioms carrierForm_eq_overlap
#print axioms homogeneousKernel_return
#print axioms homogeneousKernel_affine
#print axioms lift_affine
#print axioms lift_smul
#print axioms lift_inverse
#print axioms actual_lift_ne_zero
#print axioms homogeneous_section_transport
#print axioms actual_section_transport_affine
#print axioms homogeneousKernel_eq_cubic
#print axioms homogeneousKernel_scale
#print axioms section_all_charts
#print axioms kernel_all_charts
#print axioms finite_homogeneous_transport
