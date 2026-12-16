import Drk.Papers.DistinguishedReproducingKernel.History
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Module.Torsion.Free

/-!
Pointwise determinant cancellation for the SAME actual action and its recursive
history. No topology, differentiability, whole-state norm, covariance, or fixed
whole state is required. The determinant output formula remains a verified
realization input; it is not inferred merely from proper carriage.
-/

namespace Drk.FPL.DeterminantConnections

open Drk.DRK Drk.DRK.RecursiveResponse

variable {Kernel State : Type*} [AddCommGroup Kernel] [Module ℂ Kernel]

/-- Exact return fixes a scalar multiplying the actual maintained kernel to one.
The two whole outputs are allowed to have different supplied names. -/
-- Review role: BRIDGE | DeterminantConnections.scalar_one_of_exact_output
theorem scalar_one_of_exact_output (P : ClosureProposal Kernel State)
    {s t u : State} {c : ℂ}
    (hout : P.action s = some (c • P.kernel, t)) (hexact : P.ExactReturn s u) :
    c = 1 := by
  have hk := congrArg Prod.fst (Option.some.inj (hout.symm.trans hexact))
  exact smul_left_injective ℂ P.kernel_ne_zero (by simpa using hk)

/-- Determinant-one is obtained by scalar cancellation, before any calculus. -/
-- Review role: BRIDGE | DeterminantConnections.determinant_one_of_exact_output
theorem determinant_one_of_exact_output {n : Type*} [Fintype n] [DecidableEq n]
    (P : ClosureProposal Kernel State) (U : Matrix n n ℂ) {s t u : State}
    (hout : P.action s = some (U.det • P.kernel, t)) (hexact : P.ExactReturn s u) :
    U.det = 1 := scalar_one_of_exact_output P hout hexact

/-- Forward reproduction supplies the exact return; it is not a second matrix
normalization assumption. -/
-- Review role: BRIDGE | DeterminantConnections.determinant_one_of_admitted_output
theorem determinant_one_of_admitted_output {n : Type*} [Fintype n] [DecidableEq n]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (U : Matrix n n ℂ) {s t : State} (hs : D.admitted s)
    (hout : P.action s = some (U.det • P.kernel, t)) : U.det = 1 := by
  obtain ⟨u, hu⟩ := B.continues hs
  exact determinant_one_of_exact_output P U hout hu.2.1

/-- A computed non-unit determinant at any proposed output rules out its
admission on this same reproductive branch. -/
-- Review role: BRIDGE | DeterminantConnections.determinant_defect_excludes_admission
theorem determinant_defect_excludes_admission {n : Type*} [Fintype n] [DecidableEq n]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (U : Matrix n n ℂ) {s t : State}
    (hout : P.action s = some (U.det • P.kernel, t)) (hdefect : U.det ≠ 1) :
    ¬ D.admitted s := fun hs => hdefect (determinant_one_of_admitted_output P D B U hs hout)

section Recursion
variable [Zero State]

/-- Induction has already established renewed admission in `orbit_admitted`.
The same verified construction formula therefore forces determinant one at
EVERY actual successor, with no separate determinant premise at later stages. -/
-- Review role: BRIDGE | DeterminantConnections.orbit_determinant_one
theorem orbit_determinant_one {n : Type*} [Fintype n] [DecidableEq n]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (U : State → Matrix n n ℂ)
    (hformula : ∀ x, D.admitted x →
      P.action x = some ((U x).det • P.kernel, P.successor x))
    {s : State} (hs : D.admitted s) (j : ℕ) : (U (orbit P j s)).det = 1 :=
  determinant_one_of_admitted_output P D B _ (orbit_admitted P D B hs j)
    (hformula _ (orbit_admitted P D B hs j))

/-- One actual future determinant defect excludes the original admitted state.
This contrapositive uses the actual iterated successor, not a reset evolution. -/
-- Review role: BRIDGE | DeterminantConnections.future_determinant_defect_excludes_admission
theorem future_determinant_defect_excludes_admission {n : Type*} [Fintype n] [DecidableEq n]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (U : State → Matrix n n ℂ)
    (hformula : ∀ x, D.admitted x →
      P.action x = some ((U x).det • P.kernel, P.successor x))
    {s : State} (hdefect : ∃ j, (U (orbit P j s)).det ≠ 1) : ¬ D.admitted s := by
  intro hs
  obtain ⟨j, hj⟩ := hdefect
  exact hj (orbit_determinant_one P D B U hformula hs j)

/-- Conversely, one may use the directly calculated output at a later state;
no uniform formula for all states is needed to reject that history. -/
-- Review role: BRIDGE | DeterminantConnections.future_computed_output_excludes_admission
theorem future_computed_output_excludes_admission {n : Type*} [Fintype n] [DecidableEq n]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (U : Matrix n n ℂ) {s t : State} (j : ℕ)
    (hout : P.action (orbit P j s) = some (U.det • P.kernel, t))
    (hdefect : U.det ≠ 1) : ¬ D.admitted s := by
  intro hs
  exact determinant_defect_excludes_admission P D B U hout hdefect
    (orbit_admitted P D B hs j)

end Recursion
end Drk.FPL.DeterminantConnections
