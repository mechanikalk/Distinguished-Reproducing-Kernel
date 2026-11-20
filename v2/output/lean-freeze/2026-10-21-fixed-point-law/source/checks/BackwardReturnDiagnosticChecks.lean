import Drk.Papers.NoFreeParameters.KernelJetGenerator

/-!
Backward return diagnostic on the same explicit CH³ chart kernel.
The generator is ONE bracket of two off-diagonal tangent displacements.
Its exponential is an exact kernel symmetry, but its proposed common
two-term quarter return (a = 0, b = 1) has a literal kernel defect.
This tests the distinction between the intermediate conditions; it is NOT
a counterexample to the complete DRK datum or its actual whole-state action.
-/

noncomputable section
namespace Drk.Audit.BackwardReturnDiagnostic

open Drk.FPL

private def first : Fin 3 → ℂ := ![1, 0, 0]
private def second : Fin 3 → ℂ := ![0, 1, 0]
private def q : Matrix (Fin 3) (Fin 3) ℂ :=
  CommutatorSelection.tangentGenerator first second

-- The nonzero entries are genuinely off diagonal, not scalar transport.
private theorem q_matrix : q = !![0, 1, 0; -1, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [q, CommutatorSelection.tangentGenerator, CommutatorSelection.pairBlock,
      first, second, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]

private theorem q_square : q * q = Matrix.diagonal ![-1, -1, 0] := by
  rw [q_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal]

private theorem q_ne_zero : q ≠ 0 := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A 0 1) h
  norm_num [q_matrix] at he

-- The complete kernel is preserved, not merely sampled at finitely many points.
private theorem kernel_exp_return (compact : Bool) (p : ℕ) (t : ℝ) (z w : Fin 3 → ℂ) :
    KernelJetCarrier.kernel compact p ((KernelJetGenerator.flow q t).mulVec z)
      ((KernelJetGenerator.flow q t).mulVec w) = KernelJetCarrier.kernel compact p z w :=
  KernelJetGenerator.commutator_flow_preserves_kernel compact p first second z w t

private def testPoint : Fin 3 → ℂ := ![0, 0, 1 / 2]

-- q is exactly the common two-term proposal 0 I + 1 q.
private theorem quarter_point_return : q.mulVec testPoint = 0 := by
  rw [q_matrix]
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, testPoint]

-- CH³ has exponent n+1=4. This is a directional change of K itself.
private theorem literal_kernel_defect :
    KernelJetCarrier.kernel false 4 (q.mulVec testPoint) (q.mulVec testPoint) = 1 ∧
      KernelJetCarrier.kernel false 4 testPoint testPoint = (256 / 81 : ℂ) ∧
      KernelJetCarrier.kernel false 4 (q.mulVec testPoint) (q.mulVec testPoint) ≠
        KernelJetCarrier.kernel false 4 testPoint testPoint := by
  have hreturned :
      KernelJetCarrier.kernel false 4 (q.mulVec testPoint) (q.mulVec testPoint) = 1 := by
    rw [quarter_point_return]
    exact KernelJetCarrier.kernel_origin false 4 0
  have horiginal : KernelJetCarrier.kernel false 4 testPoint testPoint = (256 / 81 : ℂ) := by
    norm_num [KernelJetCarrier.kernel, KernelJetCarrier.overlap, testPoint, Fin.sum_univ_succ,
      map_ofNat]
  refine ⟨hreturned, horiginal, ?_⟩
  rw [hreturned, horiginal]
  norm_num

#print axioms q_matrix
#print axioms q_square
#print axioms q_ne_zero
#print axioms kernel_exp_return
#print axioms quarter_point_return
#print axioms literal_kernel_defect

end Drk.Audit.BackwardReturnDiagnostic
