import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Drk.Papers.NoFreeParameters.SuccessiveReturnEvaluation
import Drk.Papers.NoFreeParameters.ConjunctiveReturn

/-! Hermitian label generator and exact event exponential.
Here one evaluation is unit time: H = (pi/2) iQ. The manuscript's label
operator is iQ with one event at time pi/2. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.HamiltonianReturn

open Matrix GlobalReturnSuccessor SuccessiveReturnEvaluation
open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The self-adjoint representative with one quarter return per unit time. -/
-- Review role: SUPPORT | HamiltonianReturn.hamiltonian
def hamiltonian (Q : Matrix n n ℂ) : Matrix n n ℂ :=
  (Real.pi / 2 : ℝ) • (Complex.I • Q)

omit [Fintype n] [DecidableEq n] in

/-- Skewness of the same Q makes its calculated H Hermitian. -/
-- Review role: BRIDGE | HamiltonianReturn.hamiltonian_isHermitian
theorem hamiltonian_isHermitian (Q : Matrix n n ℂ)
    (hQ : Q.conjTranspose = -Q) : (hamiltonian Q).IsHermitian := by
  change (hamiltonian Q).conjTranspose = hamiltonian Q
  simp [hamiltonian, conjTranspose_smul, hQ, smul_neg]

omit [Fintype n] [DecidableEq n] in

private theorem schrodinger_argument (Q : Matrix n n ℂ) (t : ℝ) :
    (-((t : ℂ) * Complex.I)) • hamiltonian Q = (t * (Real.pi / 2)) • Q := by
  ext i j
  simp only [hamiltonian, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring_nf
  simp
  ring

variable (compact : Bool) (Index : Type*) (δ : ℂ) (ν : Vec)

/-- The existing admitted state's quadratic gives the entire exponential
formula. No Hermitian, unitary or quadratic identity is supplied separately. -/
-- Review role: BRIDGE | HamiltonianReturn.actual_exponential_formula
theorem actual_exponential_formula {s : State compact Index}
    (hs : Admitted compact Index δ ν s) (t : ℝ) :
    NormedSpace.exp ((-((t : ℂ) * Complex.I)) • hamiltonian (sharedReturn δ ν)) =
      Real.cos (t * (Real.pi / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Real.sin (t * (Real.pi / 2)) • sharedReturn δ ν := by
  rw [schrodinger_argument]
  simpa [ConjunctiveReturn.normalized] using
    ConjunctiveReturn.exponential_formula (sharedReturn δ ν) (w := 1)
      (by norm_num)
      (by simpa using actual_two_return_matrix compact Index δ ν hs)
      (t * (Real.pi / 2))

/-- At one evaluation the exponential is the same actual return Q. -/
-- Review role: BRIDGE | HamiltonianReturn.actual_exponential_return
theorem actual_exponential_return {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    NormedSpace.exp ((-Complex.I) • hamiltonian (sharedReturn δ ν)) =
      sharedReturn δ ν := by
  simpa using actual_exponential_formula compact Index δ ν hs 1

/-- The calculated half-turn and four-step carrier cycle in Hamiltonian form. -/
-- Review role: BRIDGE | HamiltonianReturn.actual_exponential_cycle
theorem actual_exponential_cycle {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    NormedSpace.exp ((-(2 * Complex.I)) • hamiltonian (sharedReturn δ ν)) = -1 ∧
      NormedSpace.exp ((-(4 * Complex.I)) • hamiltonian (sharedReturn δ ν)) = 1 := by
  constructor
  · convert actual_exponential_formula compact Index δ ν hs 2 using 1
    norm_num [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
  · convert actual_exponential_formula compact Index δ ν hs 4 using 1
    norm_num [show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring]

/-- Regenerating Q from the produced frame regenerates the same H. -/
-- Review role: BRIDGE | HamiltonianReturn.actual_hamiltonian_regenerated
theorem actual_hamiltonian_regenerated {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    hamiltonian (stateGenerator ((proposal compact Index δ ν).successor s)) =
      hamiltonian (stateGenerator s) := by
  rw [hs.2.2]
  exact congrArg hamiltonian (generator_regenerated compact Index δ ν hs)

end Drk.FPL.HamiltonianReturn
