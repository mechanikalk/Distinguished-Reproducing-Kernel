import Drk.Papers.NoFreeParameters.ProducedPhaseReconstruction

/-!
The full decoded complex two-vector admits a quaternionic real-linear action:
the existing companion at phase one anticommutes with uniform multiplication
by i and squares to minus the identity. This is impossible on a single complex
line, but consistent on the full four-real-dimensional decoded carrier.
Here uniform multiplication by i is different from the actual anchor-fixing
input circle diag(1,i). This J moves the coordinate anchor, so it is not a
lift of that same anchor stabilizer. Its role is to audit the domain of the
one-complex-line negative-square argument.

The action is antiunitary: it conjugates the scalar kernel, rather than fixing
that exact scalar representative. Its section label is recovered by the same
spatial decoder. These identities audit the one-line obstruction's domain;
they are not a claim that this action realizes the full reproductive datum.
-/

noncomputable section
namespace Drk.FPL.QuaternionicDecodedCarrier

open KernelJetCarrier KernelSectionTransport GlobalReturnSuccessor
  CarriedAnchorFrame ProducedPhaseReconstruction

/-- Reuse the calculated companion, bundled as a real-linear endomorphism. -/
-- Review role: SUPPORT | QuaternionicDecodedCarrier.jCarrier
def jCarrier : Vec →ₗ[ℝ] Vec where
  toFun := companion 1
  map_add' z w := by
    funext a
    fin_cases a <;> simp [companion, mul_add]
  map_smul' r z := by
    funext a
    fin_cases a <;> simp [companion, Complex.real_smul]

/-- Quaternionic j reverses the uniform complex structure on the full carrier. -/
-- Review role: MAIN | QuaternionicDecodedCarrier.jCarrier_anticommutes_i
theorem jCarrier_anticommutes_i (z : Vec) :
    jCarrier (Complex.I • z) = -Complex.I • jCarrier z := by
  funext a
  fin_cases a <;> simp [jCarrier, companion]

/-- Its negative square is compatible with two complex coordinates. -/
-- Review role: MAIN | QuaternionicDecodedCarrier.jCarrier_square
theorem jCarrier_square (z : Vec) : jCarrier (jCarrier z) = -z := by
  funext a
  fin_cases a <;> simp [jCarrier, companion]

/-- The Hermitian pairing conjugates, with its real metric unchanged. -/
-- Review role: MAIN | QuaternionicDecodedCarrier.overlap_jCarrier
theorem overlap_jCarrier (z w : Vec) :
    overlap (jCarrier z) (jCarrier w) = star (overlap z w) := by
  simp [overlap, Fin.sum_univ_two, jCarrier, companion, mul_comm, add_comm]

-- Review role: BRIDGE | QuaternionicDecodedCarrier.real_metric_jCarrier
theorem real_metric_jCarrier (z w : Vec) :
    (overlap (jCarrier z) (jCarrier w)).re = (overlap z w).re := by
  rw [overlap_jCarrier]
  simp

/-- Calculate both signed kernel transports before imposing exact scalar
preservation. Antiunitarity gives conjugation, not the required equality. -/
-- Review role: MAIN | QuaternionicDecodedCarrier.kernel_jCarrier
theorem kernel_jCarrier (compact : Bool) (p : ℕ) (z w : Vec) :
    kernel compact p (jCarrier z) (jCarrier w) = star (kernel compact p z w) := by
  cases compact <;> simp [kernel, overlap_jCarrier]

/-- The full section decoder recovers this transformed two-vector directly. -/
-- Review role: MAIN | QuaternionicDecodedCarrier.decoded_jCarrier
theorem decoded_jCarrier (compact : Bool) (w : Vec) :
    labelFromSection (kernelSection compact 3 (jCarrier w)) = jCarrier w :=
  labelFromSection_kernelSection compact (jCarrier w)

/-- The old scalar axis is not preserved as an unoriented real or complex line. -/
-- Review role: DIAGNOSTIC | QuaternionicDecodedCarrier.jCarrier_moves_scalar_axis
theorem jCarrier_moves_scalar_axis :
    jCarrier (![1, 0] : Vec) ∉ Submodule.span ℂ {(![1, 0] : Vec)} := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have heq := congrFun hc 1
  norm_num [jCarrier, companion] at heq

/-- The kernel conjugation is genuinely different from exact scalar return,
already on two interior labels of the actual degree-three chart. -/
-- Review role: DIAGNOSTIC | QuaternionicDecodedCarrier.kernel_jCarrier_not_exact
theorem kernel_jCarrier_not_exact (compact : Bool) :
    kernel compact 3 (jCarrier (![1 / 2, 0] : Vec))
        (jCarrier (![Complex.I / 2, 0] : Vec)) ≠
      kernel compact 3 (![1 / 2, 0] : Vec) (![Complex.I / 2, 0] : Vec) := by
  rw [kernel_jCarrier]
  intro h
  have hi := congrArg Complex.im h
  cases compact <;>
    norm_num [kernel, overlap, Fin.sum_univ_two, Complex.star_def, map_ofNat,
      Complex.mul_re, Complex.mul_im,
      Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pow_succ] at hi

end Drk.FPL.QuaternionicDecodedCarrier
