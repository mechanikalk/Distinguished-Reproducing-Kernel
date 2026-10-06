import Drk.Papers.NoFreeParameters.SuccessiveReturnEvaluation
import Drk.Papers.NoFreeParameters.ConjunctiveReturn

/-!
The Hermitian logarithm of the existing shared quarter return. H is calculated
from Q, not added to the state or supplied as an independent operator. Admission
supplies the already proved carried-frame quadratic. The Schrödinger form uses
one evaluation as unit time: H = (π/2) i Q, so exp(-iH) = Q.

These identities represent the constructed return on its tangent and homogeneous
carriers. They do not assert that all DRK actions have this form, or impose a
single-frequency Hamiltonian on the complete space of sections.
-/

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

/-- The same H on the homogeneous carrier, with zero on its distinguished line. -/
-- Review role: SUPPORT | HamiltonianReturn.fullHamiltonian
def fullHamiltonian (Q : Matrix n n ℂ) : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ :=
  IntrinsicDeterminantLine.carrier (hamiltonian Q) 0

omit [Fintype n] [DecidableEq n] in
/-- Self-adjointness is preserved on the complete homogeneous carrier. -/
-- Review role: BRIDGE | HamiltonianReturn.fullHamiltonian_isHermitian
theorem fullHamiltonian_isHermitian (Q : Matrix n n ℂ)
    (hQ : Q.conjTranspose = -Q) : (fullHamiltonian Q).IsHermitian := by
  change (fullHamiltonian Q).conjTranspose = fullHamiltonian Q
  simp only [fullHamiltonian, IntrinsicDeterminantLine.carrier, zero_smul,
    Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    (hamiltonian_isHermitian Q hQ).eq]

private def diagHom : (Matrix n n ℂ × Matrix (Fin 1) (Fin 1) ℂ) →+*
    Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ where
  toFun p := Matrix.fromBlocks p.1 0 0 p.2
  map_one' := Matrix.fromBlocks_one
  map_zero' := Matrix.fromBlocks_zero
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Matrix.fromBlocks_add, add_zero]
  map_mul' p q := by simp [Matrix.fromBlocks_multiply]

private theorem diagHom_continuous : Continuous (diagHom (n := n)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  cases i <;> cases j <;> simp [diagHom, Matrix.fromBlocks] <;> fun_prop

/-- The complete exponential retains the line factor exp(0)=1. -/
-- Review role: BRIDGE | HamiltonianReturn.full_exponential_formula
theorem full_exponential_formula (Q : Matrix n n ℂ) (c : ℂ) :
    NormedSpace.exp (c • fullHamiltonian Q) =
      IntrinsicDeterminantLine.carrier (NormedSpace.exp (c • hamiltonian Q)) 1 := by
  rw [show c • fullHamiltonian Q =
    IntrinsicDeterminantLine.carrier (c • hamiltonian Q) 0 by
      simp [fullHamiltonian, IntrinsicDeterminantLine.carrier, Matrix.fromBlocks_smul]]
  simpa [diagHom, IntrinsicDeterminantLine.carrier] using
    (NormedSpace.map_exp diagHom diagHom_continuous
      (c • hamiltonian Q, (0 : Matrix (Fin 1) (Fin 1) ℂ))).symm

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

/-- The actual produced content is the inverse pullback of this very
exponential. H does not define a replacement whole-state successor. -/
-- Review role: BRIDGE | HamiltonianReturn.actual_successor_content
theorem actual_successor_content {s : State compact Index}
    (hs : Admitted compact Index δ ν s) (i : Index) (z : Vec) :
    (((proposal compact Index δ ν).successor s).content i : Section) z =
      (s.content i : Section)
        ((NormedSpace.exp ((-Complex.I) • hamiltonian (sharedReturn δ ν))).conjTranspose.mulVec z) := by
  rw [actual_exponential_return compact Index δ ν hs]
  rfl

/-- One exponential is the existing full return, including its line action. -/
-- Review role: BRIDGE | HamiltonianReturn.actual_full_exponential_return
theorem actual_full_exponential_return {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    NormedSpace.exp ((-Complex.I) • fullHamiltonian (sharedReturn δ ν)) =
      fullCarrier δ ν := by
  rw [full_exponential_formula, actual_exponential_return compact Index δ ν hs]
  rfl

/-- The homogeneous half-turn is diag(-I₂,1); four evaluations give I₃. -/
-- Review role: BRIDGE | HamiltonianReturn.actual_full_exponential_cycle
theorem actual_full_exponential_cycle {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    NormedSpace.exp ((-(2 * Complex.I)) • fullHamiltonian (sharedReturn δ ν)) =
        IntrinsicDeterminantLine.carrier (-1 : Matrix (Fin 2) (Fin 2) ℂ) 1 ∧
      NormedSpace.exp ((-(4 * Complex.I)) • fullHamiltonian (sharedReturn δ ν)) = 1 := by
  constructor
  · rw [full_exponential_formula, (actual_exponential_cycle compact Index δ ν hs).1]
  · rw [full_exponential_formula, (actual_exponential_cycle compact Index δ ν hs).2]
    simp [IntrinsicDeterminantLine.carrier, Matrix.fromBlocks_one]

end Drk.FPL.HamiltonianReturn
