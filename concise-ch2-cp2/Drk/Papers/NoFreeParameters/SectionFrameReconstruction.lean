import Drk.Papers.NoFreeParameters.KernelSectionTransport
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Decode an ordered family of explicit kernel sections in arbitrary finite
complex dimension. For either signed kernel and nonzero degree p, first
spatial jets recover each label. Transporting those sections consequently
multiplies the decoded frame by the same matrix, with no separately supplied
readout-covariance premise.

The derivatives concern the explicit chart sections near the origin. No
global RKHS membership for arbitrary labels or derivative-limit interchange
is asserted. The coefficient 1/p decodes a label; it does not rescale K.
An actual successor must still supply the ordered family and its nonzero
determinant. These calculations neither supply that family nor select n.
-/

noncomputable section
namespace Drk.FPL.SectionFrameReconstruction

open Matrix KernelJetCarrier KernelSectionTransport

abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Section (n : ℕ) := Vec n → ℂ

/-- The explicit kernel's first spatial jets decode its section label. -/
-- Review role: SUPPORT | SectionFrameReconstruction.labelFromSection
def labelFromSection {n : ℕ} (p : ℕ) (f : Section n) : Vec n := fun j =>
  (1 / (p : ℂ)) * star (deriv
    (fun t : ℝ => f (t • ((Pi.single j (1 : ℂ)) : Vec n))) 0)

/-- Decode every indexed section into one column, preserving their order. -/
-- Review role: SUPPORT | SectionFrameReconstruction.frameFromSections
def frameFromSections {n : ℕ} (p : ℕ) (f : Fin n → Section n) :
    Matrix (Fin n) (Fin n) ℂ := fun row col => labelFromSection p (f col) row

/-- Both signs have the same spatial first derivative at the chart origin. -/
-- Review role: BRIDGE | SectionFrameReconstruction.kernel_spatial_derivative
theorem kernel_spatial_derivative {n : ℕ} (compact : Bool) (p : ℕ) (w v : Vec n) :
    HasDerivAt (fun t : ℝ => kernelSection compact p w (t • v))
      ((p : ℂ) * overlap v w) 0 := by
  have hleft (t : ℝ) : overlap (t • v) w = (t : ℂ) * overlap v w := by
    simp [overlap, Complex.real_smul, Finset.mul_sum, mul_assoc]
  have heq : (fun t : ℝ => kernelSection compact p w (t • v)) =
      (fun t : ℝ => kernel compact p v (t • w)) := by
    funext t
    simp only [kernelSection, kernel, hleft, overlap_real_smul_right]
  rw [heq]
  exact kernel_first_derivative compact p v w

/-- Nonzero kernel degree makes the label recoverable without a new input. -/
-- Review role: BRIDGE | SectionFrameReconstruction.labelFromSection_kernelSection
theorem labelFromSection_kernelSection {n : ℕ} (compact : Bool) (p : ℕ)
    (hp : p ≠ 0) (w : Vec n) : labelFromSection p (kernelSection compact p w) = w := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  ext j
  rw [labelFromSection, (kernel_spatial_derivative compact p w
    ((Pi.single j (1 : ℂ)) : Vec n)).deriv]
  simp [overlap, Pi.single_apply, hpC]

/-- Derive decoded-label transport from the already calculated section pullback. -/
-- Review role: BRIDGE | SectionFrameReconstruction.labelFromSection_pullback
theorem labelFromSection_pullback {n : ℕ} (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : Matrix (Fin n) (Fin n) ℂ) (w : Vec n) :
    labelFromSection p (pullback U (kernelSection compact p w)) = U.mulVec w := by
  rw [pullback_section, labelFromSection_kernelSection compact p hp]

/-- The decoded ordered frame is exactly the matrix of section labels. -/
-- Review role: BRIDGE | SectionFrameReconstruction.frameFromSections_labels
theorem frameFromSections_labels {n : ℕ} (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (f : Fin n → Section n) (w : Fin n → Vec n)
    (hsection : ∀ j, f j = kernelSection compact p (w j)) :
    frameFromSections p f = fun row col => w col row := by
  ext row col
  change labelFromSection p (f col) row = w col row
  rw [hsection, labelFromSection_kernelSection compact p hp]

/-- Covariance is computed from section transport, rather than supplied as an
extra hreadout. Matrix unitarity is unnecessary for this local identity. -/
-- Review role: BRIDGE | SectionFrameReconstruction.frameFromSections_covariant
theorem frameFromSections_covariant {n : ℕ} (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → Section n) (w : Fin n → Vec n)
    (hsection : ∀ j, f j = kernelSection compact p (w j)) :
    frameFromSections p (fun j => pullback U (f j)) = U * frameFromSections p f := by
  ext row col
  change labelFromSection p (pullback U (f col)) row =
    ∑ k, U row k * labelFromSection p (f col) k
  rw [hsection col, labelFromSection_pullback compact p hp,
    labelFromSection_kernelSection compact p hp]
  rfl

/-- The frame determinant transforms by the same matrix determinant. -/
-- Review role: BRIDGE | SectionFrameReconstruction.frame_determinant_covariant
theorem frame_determinant_covariant {n : ℕ} (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → Section n) (w : Fin n → Vec n)
    (hsection : ∀ j, f j = kernelSection compact p (w j)) :
    (frameFromSections p (fun j => pullback U (f j))).det =
      U.det * (frameFromSections p f).det := by
  rw [frameFromSections_covariant compact p hp U f w hsection, Matrix.det_mul]

/-- Covariance does not supply a nondegenerate frame: labels on one line give
zero determinant as soon as there are at least two columns. -/
-- Review role: BRIDGE | SectionFrameReconstruction.axial_sections_frame_determinant_zero
theorem axial_sections_frame_determinant_zero {n : ℕ} (hn : 2 ≤ n)
    (compact : Bool) (p : ℕ) (hp : p ≠ 0) (u : Vec n) (c : Fin n → ℂ)
    (f : Fin n → Section n)
    (hsection : ∀ j, f j = kernelSection compact p (c j • u)) :
    (frameFromSections p f).det = 0 := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hframe : frameFromSections p f = Matrix.vecMulVec u c := by
    ext row col
    change labelFromSection p (f col) row = u row * c col
    rw [hsection col, labelFromSection_kernelSection compact p hp]
    exact mul_comm _ _
  rw [hframe]
  exact Matrix.det_vecMulVec u c

end Drk.FPL.SectionFrameReconstruction
