import ArithmeticKernelReturn
import KernelCoreTransport

/-! The scalar action induced by the actual section integral. The carrier is
the complex evaluation value with its ordinary squared-modulus pairing, not
an identification of the full radial germ with a holomorphic kernel section.
No preservation or arithmetic-root admission premise is added. -/

namespace CompactDualSpectrum

open MeasureTheory
open scoped InnerProductSpace

/-- This operator is determined by `P(d*f)(z) = d*P(f)(z)` below. -/
noncomputable def reciprocalReadoutTransport (s : ℂ) (t : ℝ) : ℂ →L[ℂ] ℂ :=
  (arithmeticPacketFrame s t) 1 1 • ContinuousLinearMap.id ℂ ℂ

@[simp] theorem reciprocalReadoutTransport_apply (s : ℂ) (t : ℝ) (v : ℂ) :
    reciprocalReadoutTransport s t v = (arithmeticPacketFrame s t) 1 1 * v := rfl

/-- Covariance is calculated from the integral, not supplied as `hresponse`.
The statement includes both signs and hence every arithmetic-root parameter. -/
theorem reciprocalReadoutTransport_generated (eps : ℤ) (s : ℂ) (t : ℝ)
    (f : CompactChart → ℂ) (z : CompactChart) :
    kernelSectionAction eps (fun w => (arithmeticPacketFrame s t) 1 1 * f w) z =
      reciprocalReadoutTransport s t (kernelSectionAction eps f z) :=
  kernelSectionAction_scale eps _ f z

/-- One nonzero evaluation uniquely determines a complex-linear scalar
implementation of this same integral action. -/
theorem reciprocalReadoutTransport_unique (eps : ℤ) (s : ℂ) (t : ℝ)
    (f : CompactChart → ℂ) (z : CompactChart)
    (hf : kernelSectionAction eps f z ≠ 0) (U : ℂ →L[ℂ] ℂ)
    (hU : U (kernelSectionAction eps f z) =
      kernelSectionAction eps (fun w => (arithmeticPacketFrame s t) 1 1 * f w) z) :
    U = reciprocalReadoutTransport s t := by
  rw [reciprocalReadoutTransport_generated] at hU
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = (v / kernelSectionAction eps f z) • kernelSectionAction eps f z := by
    simp [smul_eq_mul, hf]
  rw [hv, map_smul, map_smul, hU]

/-- The reference value 1 spans the scalar evaluation carrier. This does not
assert that the full arithmetic jet lies in a native section Hilbert space. -/
theorem scalarReadout_mem_kernelCore (v : ℂ) :
    v ∈ kernelSectionCore (fun _ : Unit => (1 : ℂ)) := by
  apply Submodule.le_topologicalClosure
  simp

/-- Use exact kernel return inside the integral before reading the scalar.
The closure witness is consumed here; its output operator is not independent. -/
theorem reciprocalReadoutTransport_from_closure
    {C : (CompactChart → CompactChart → ℂ) → (CompactChart → CompactChart → ℂ)}
    (S : Drk.ExactClosedState (compactKernelClosureProblem C))
    (s : ℂ) (t : ℝ) (f : CompactChart → ℂ) (z : CompactChart) :
    (∫ w, S.closureOutput.1 z w *
      ((arithmeticPacketFrame s t) 1 1 * f w) ∂signedSectionMeasure 1) =
      reciprocalReadoutTransport s t (kernelSectionAction 1 f z) := by
  rw [compactClosure_section_evaluation, reciprocalReadoutTransport_generated]

/-- Generate the same operator after any number of calculated kernel returns.
This uses the existing evaluated moment recursion, with no closure witness. -/
theorem reciprocalReadoutTransport_from_moment_recursion (n : ℕ)
    (s : ℂ) (t : ℝ) (f : CompactChart → ℂ) (z : CompactChart) :
    (∫ w, compactMomentReturnedKernel n z w *
      ((arithmeticPacketFrame s t) 1 1 * f w) ∂signedSectionMeasure 1) =
      reciprocalReadoutTransport s t (kernelSectionAction 1 f z) := by
  simp only [compactMomentReturnedKernel_eq]
  exact reciprocalReadoutTransport_generated 1 s t f z

/-- The reference pairing is evaluated without a preservation premise. -/
theorem reciprocalReadoutTransport_reference_pairing {b : ℝ} (hb : 0 < b) (s : ℂ) :
    ⟪reciprocalReadoutTransport s (Real.log b) 1,
      reciprocalReadoutTransport s (Real.log b) 1⟫_ℂ =
      (denominatorResidual b s : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast
  simpa only [reciprocalReadoutTransport_apply, mul_one] using
    congrArg (RCLike.ofReal : ℝ → ℂ) (arithmeticPacketFrame_reciprocal_norm hb s)

/-- Generate the exact section-pairing input expected by the earlier core
theorem. It holds precisely on the critical line, not for every parameter. -/
theorem reciprocalReadoutTransport_kernel_pairing_iff {b : ℝ}
    (hb : 0 < b) (hb1 : b ≠ 1) (s : ℂ) :
    (∀ _i _j : Unit,
      ⟪reciprocalReadoutTransport s (Real.log b) 1,
        reciprocalReadoutTransport s (Real.log b) 1⟫_ℂ = ⟪(1 : ℂ), 1⟫_ℂ) ↔
      s.re = 1 / 2 := by
  have hone : ⟪(1 : ℂ), 1⟫_ℂ = 1 := by norm_num [RCLike.inner_apply]
  simp only [reciprocalReadoutTransport_reference_pairing hb, hone, forall_const]
  norm_cast
  exact denominatorResidual_one_iff hb hb1 s

/-- Apply the existing pairing theorem with the generated operator and the
proved core membership. There is no separate pairing-preservation hypothesis. -/
theorem reciprocalReadoutTransport_pairing_iff {b : ℝ}
    (hb : 0 < b) (hb1 : b ≠ 1) (s : ℂ) :
    (∀ v w : ℂ,
      ⟪reciprocalReadoutTransport s (Real.log b) v,
        reciprocalReadoutTransport s (Real.log b) w⟫_ℂ = ⟪v, w⟫_ℂ) ↔
      s.re = 1 / 2 := by
  constructor
  · intro h
    exact (reciprocalReadoutTransport_kernel_pairing_iff hb hb1 s).mp
      (fun _ _ => h 1 1)
  · intro hs v w
    exact kernel_transport_pairing_on_core (fun _ : Unit => (1 : ℂ))
      (reciprocalReadoutTransport s (Real.log b))
      ((reciprocalReadoutTransport_kernel_pairing_iff hb hb1 s).mpr hs)
      (scalarReadout_mem_kernelCore v) (scalarReadout_mem_kernelCore w)

/-- A regression parameter, not an asserted arithmetic zero. The determinant
is one while the computed positive pairing is not preserved. -/
example :
    (arithmeticPacketFrame (1 / 4 : ℂ) (Real.log 4)).det = 1 ∧
      ¬(∀ v w : ℂ,
        ⟪reciprocalReadoutTransport (1 / 4) (Real.log 4) v,
          reciprocalReadoutTransport (1 / 4) (Real.log 4) w⟫_ℂ = ⟪v, w⟫_ℂ) := by
  constructor
  · exact arithmeticPacketFrame_det_one _ _
  · rw [reciprocalReadoutTransport_pairing_iff (by norm_num) (by norm_num)]
    norm_num

end CompactDualSpectrum

#print axioms CompactDualSpectrum.reciprocalReadoutTransport_generated
#print axioms CompactDualSpectrum.reciprocalReadoutTransport_unique
#print axioms CompactDualSpectrum.scalarReadout_mem_kernelCore
#print axioms CompactDualSpectrum.reciprocalReadoutTransport_from_closure
#print axioms CompactDualSpectrum.reciprocalReadoutTransport_from_moment_recursion
#print axioms CompactDualSpectrum.reciprocalReadoutTransport_reference_pairing
#print axioms CompactDualSpectrum.reciprocalReadoutTransport_kernel_pairing_iff
#print axioms CompactDualSpectrum.reciprocalReadoutTransport_pairing_iff
