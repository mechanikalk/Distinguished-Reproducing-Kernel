import PhaseRecovery

/-!
A concrete ambiguity of the raw sesquilinear pairing recovered from cubic
kernel values. This is not a counterexample to a primitive fixed-point claim:
the scalar field and the existing chart/kernel semantics remain supplied.
The normalized pairing and geometric readouts agree exactly.
-/

namespace Concise.PhaseAmbiguity

noncomputable section

open ArbitraryHermitianGeometry HermitianCycles GenericTraceProjectors
open NoncompactPairing PhaseRecovery

def zeta : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

theorem zeta_cube : zeta ^ 3 = 1 := by
  have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 := congrArg (fun t : ℝ => Real.sqrt 3 * t) hs
  apply Complex.ext <;>
    simp [zeta, pow_succ, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [hs, hs3]

theorem zeta_ne_one : zeta ≠ 1 := by
  intro h
  have h' := congrArg Complex.re h
  norm_num [zeta] at h'

def phaseForm (compact : Bool) : HermitianForm Homogeneous :=
  zeta • signedForm compact

theorem phaseForm_compatible (compact : Bool) :
    BallKernelCompatible compact (phaseForm compact) :=
  kernel_compatible_of_phase compact zeta zeta_cube

theorem phaseForm_ne_signed (compact : Bool) :
    phaseForm compact ≠ signedForm compact := by
  intro h
  have h' := congrArg (fun F : HermitianForm Homogeneous => F anchor anchor) h
  apply zeta_ne_one
  simpa only [phaseForm, LinearMap.smul_apply, smul_eq_mul, signed_anchor,
    mul_one] using h'

theorem phaseForm_normalized (compact : Bool) :
    ((phaseForm compact) anchor anchor)⁻¹ • phaseForm compact = signedForm compact :=
  kernel_pairing_normalized compact (phaseForm compact) (phaseForm_compatible compact)

theorem phaseForm_projector (compact : Bool) (p : Homogeneous) :
    projector (phaseForm compact) p = projector (signedForm compact) p :=
  kernel_projector compact (phaseForm compact) (phaseForm_compatible compact) p

theorem phaseForm_quadrance_spread (compact : Bool) (x p : Homogeneous) :
    phaseForm compact (x-projector (phaseForm compact) p x)
        (x-projector (phaseForm compact) p x) / phaseForm compact x x =
        QuadranceSpread.quadrance compact x p ∧
      phaseForm compact (projector (phaseForm compact) p x)
        (projector (phaseForm compact) p x) / phaseForm compact x x =
        QuadranceSpread.pointLineSpread compact x p :=
  kernel_quadrance_spread compact (phaseForm compact) (phaseForm_compatible compact) x p

/-- Both faces admit a compatible raw pairing distinct from the signed form,
while their normalized pairing and every actual projector agree. -/
theorem raw_pairing_ambiguity (compact : Bool) :
    ∃ B : HermitianForm Homogeneous,
      BallKernelCompatible compact B ∧ B ≠ signedForm compact ∧
      (B anchor anchor)⁻¹ • B = signedForm compact ∧
      ∀ p : Homogeneous, projector B p = projector (signedForm compact) p :=
  ⟨phaseForm compact, phaseForm_compatible compact, phaseForm_ne_signed compact,
    phaseForm_normalized compact, phaseForm_projector compact⟩

end

end Concise.PhaseAmbiguity
