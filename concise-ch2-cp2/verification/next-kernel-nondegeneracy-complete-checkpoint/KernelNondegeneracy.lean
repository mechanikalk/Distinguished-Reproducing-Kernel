import Concise.PhaseRecovery

/-! Nondegeneracy recovered from the same physical-ball kernel response.
This successor experiment is outside the fixed119-source integration. -/
noncomputable section
namespace Concise.KernelNondegeneracy
open ArbitraryHermitianGeometry HermitianCycles GenericTraceProjectors PhaseRecovery

theorem signed_separating_left (compact : Bool) : (signedForm compact).SeparatingLeft := by
  intro x h
  have h0 := h ![1, 0, 0]
  have h1 := h ![0, 1, 0]
  have h2 := h ![0, 0, 1]
  cases compact <;>
    simp only [signedForm_apply, signedHermitian, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, star_zero, star_one,
      mul_zero, mul_one, zero_add] at h0 h1 h2
  all_goals
    ext i
    fin_cases i <;> simp_all

theorem signed_nondegenerate (compact : Bool) : (signedForm compact).Nondegenerate := by
  refine ⟨signed_separating_left compact, ?_⟩
  intro y h
  apply signed_separating_left compact y
  intro x
  rw [signedForm_hermitian compact x y, h x, star_zero]

/-- No candidate-form nondegeneracy premise is required. -/
theorem kernel_nondegenerate (compact : Bool) (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible compact B) : B.Nondegenerate := by
  constructor
  · intro x hx
    apply (signed_nondegenerate compact).1 x
    intro y
    exact (kernel_zero_iff compact B h x y).mp (hx y)
  · intro y hy
    apply (signed_nondegenerate compact).2 y
    intro x
    exact (kernel_zero_iff compact B h x y).mp (hy x)

/-- Invertibility in any chosen basis is a consequence of kernel data. -/
theorem kernel_gram_det_nonzero (compact : Bool) (B : HermitianForm Homogeneous)
    (h : BallKernelCompatible compact B) (e : Module.Basis (Fin 3) ℂ Homogeneous) :
    (gram B e).det ≠ 0 :=
  gram_det_nonzero B e (kernel_nondegenerate compact B h)

end Concise.KernelNondegeneracy
