import Mathlib.Analysis.InnerProductSpace.PiL2
import SpectralCompatibility

/-! Direct native-kernel calculations for the proposed arithmetic transport.
The cubic kernel is realized by its third tensor power, not by an assigned
positive form on arithmetic roots. This is the cubic grade only; it makes
no claim to contain the infinite arithmetic root carrier. -/

namespace CompactDualKernelTransport

open scoped InnerProductSpace BigOperators
open CompactDualSpectrum (CompactChart compactKernel compactCartan chartOverlap)

abbrev CubicCarrier := EuclideanSpace ℂ (Fin 3 × Fin 3 × Fin 3)

def homogeneous (z : CompactChart) : Fin 3 → ℂ := ![1, z.1, z.2]

/-- The tensor coordinates include repeated symmetric monomials. Their ordinary
Euclidean inner product supplies the multinomial coefficients in `(1+<z,w>)^3`. -/
noncomputable def kernelVector (z : CompactChart) : CubicCarrier :=
  WithLp.toLp 2 (fun i => star (homogeneous z i.1 * homogeneous z i.2.1 *
    homogeneous z i.2.2))

theorem section_inner (z w : CompactChart) :
    ⟪kernelVector z, kernelVector w⟫_ℂ = compactKernel z w := by
  simp [kernelVector, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
    homogeneous, RCLike.inner_apply, compactKernel, chartOverlap, star_mul]
  ring

theorem section_norm_sq (z : CompactChart) :
    ‖kernelVector z‖ ^ 2 = (compactKernel z z).re := by
  rw [← section_inner, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Native norm preservation on every finite cubic packet follows from the
calculated kernel identity, with no arithmetic or RH premise. -/
theorem compact_packet_norm_preserved {n : ℕ} (t : ℝ)
    (z : Fin n → CompactChart) (c : Fin n → ℂ) :
    ‖∑ i, c i • kernelVector (compactCartan t (z i))‖ ^ 2 =
      ‖∑ i, c i • kernelVector (z i)‖ ^ 2 := by
  have h : ⟪∑ i, c i • kernelVector (compactCartan t (z i)),
      ∑ i, c i • kernelVector (compactCartan t (z i))⟫_ℂ =
      ⟪∑ i, c i • kernelVector (z i), ∑ i, c i • kernelVector (z i)⟫_ℂ := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, section_inner]
    simp only [compactKernel, CompactDualSpectrum.compactCartan_overlap]
  have hre := congrArg Complex.re h
  simp only [inner_self_eq_norm_sq_to_K] at hre
  norm_cast at hre

/-- The nonunit affine formula in `prop:allclasses`, used below at 2,3,4,6.
The manuscript uses a different section for the unit; no claim about that
unit section is made by this extended coordinate formula. -/
noncomputable def denominatorNode (q : ℕ) : CompactChart := ((q : ℂ)⁻¹, 0)

noncomputable def denominatorShift (a : ℕ) (z : CompactChart) : CompactChart :=
  ((a : ℂ)⁻¹ * z.1, (a : ℂ)⁻¹ * z.2)

theorem denominatorShift_comp (a b : ℕ) (z : CompactChart) :
    denominatorShift a (denominatorShift b z) = denominatorShift (a * b) z := by
  apply Prod.ext <;> simp only [denominatorShift, Nat.cast_mul, mul_inv_rev] <;> ring

theorem denominatorShift_node (a q : ℕ) :
    denominatorShift a (denominatorNode q) = denominatorNode (a * q) := by
  simp [denominatorShift, denominatorNode, Nat.cast_mul, mul_inv_rev, mul_comm]

noncomputable def pairModulus (z w : CompactChart) : ℝ :=
  Complex.normSq (compactKernel z w) /
    ((compactKernel z z).re * (compactKernel w w).re)

/-- These are normalized native overlaps, so the mismatch is not just a change
in individual section lengths. It tests the literal cubic readout, not a
different tensor-response map or the infinite arithmetic carrier. -/
theorem denominator_shift_changes_pair_modulus :
    pairModulus (denominatorNode 2) (denominatorNode 3) = (49 / 50 : ℝ) ^ 3 ∧
      pairModulus (denominatorNode 4) (denominatorNode 6) = (625 / 629 : ℝ) ^ 3 ∧
      pairModulus (denominatorNode 2) (denominatorNode 3) ≠
        pairModulus (denominatorNode 4) (denominatorNode 6) := by
  norm_num [pairModulus, denominatorNode, compactKernel, chartOverlap, Complex.normSq_apply]

/-- Even independent endpoint scalars cannot turn the specified denominator
shift on these two cubic kernel sections into a native isometry. This does
not rule out an augmented arithmetic response with different section images. -/
theorem no_cubic_denominator_isometry (U : CubicCarrier →ₗᵢ[ℂ] CubicCarrier)
    (a b : ℂ)
    (h2 : U (kernelVector (denominatorNode 2)) = a • kernelVector (denominatorNode 4))
    (h3 : U (kernelVector (denominatorNode 3)) = b • kernelVector (denominatorNode 6)) :
    False := by
  have h2n := congrArg (fun v : CubicCarrier => ‖v‖ ^ 2) h2
  have h3n := congrArg (fun v : CubicCarrier => ‖v‖ ^ 2) h3
  simp only [U.norm_map, norm_smul, mul_pow, section_norm_sq] at h2n h3n
  have hi := U.inner_map_map (kernelVector (denominatorNode 2))
    (kernelVector (denominatorNode 3))
  rw [h2, h3, inner_smul_left, inner_smul_right, section_inner, section_inner] at hi
  have hin := congrArg Complex.normSq hi
  simp only [Complex.normSq_mul, Complex.normSq_conj] at hin
  rw [Complex.normSq_eq_norm_sq a, Complex.normSq_eq_norm_sq b] at hin
  norm_num [denominatorNode, compactKernel, chartOverlap, Complex.normSq_apply] at h2n h3n hin
  nlinarith [congrArg (fun x : ℝ => x * ‖b‖ ^ 2) h2n]

end CompactDualKernelTransport

#print axioms CompactDualKernelTransport.section_inner
#print axioms CompactDualKernelTransport.compact_packet_norm_preserved
#print axioms CompactDualKernelTransport.denominatorShift_comp
#print axioms CompactDualKernelTransport.denominator_shift_changes_pair_modulus
#print axioms CompactDualKernelTransport.no_cubic_denominator_isometry
