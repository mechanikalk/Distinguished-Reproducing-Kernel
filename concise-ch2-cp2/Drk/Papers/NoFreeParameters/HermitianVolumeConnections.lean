import Drk.Papers.NoFreeParameters.DeterminantEulerReturn

/-!
Connect exact return of the SAME evaluated kernel to its Hermitian Gram
volume. This uses a nondegenerate Gram evaluation and its calculated return
formula; it does not identify the maintained kernel with an oriented complex
determinant representative. The whole successor remains unconstrained.

The computed Euler family can be excluded by a modulus defect, so its
dimension test needs neither complex determinant one nor a phase-sensitive
kernel multiplier. The evaluation formula and Gram nondegeneracy remain
explicit realization data. They are not asserted by the abstract datum.
-/

noncomputable section
namespace Drk.FPL.HermitianVolumeConnections

open Drk.DRK Drk.DRK.RecursiveResponse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Taking determinants of the complete Gram return fixes the determinant
modulus. No equality of an individual complex volume representative is used. -/
-- Review role: BRIDGE | HermitianVolumeConnections.determinant_pair_of_gram_return
theorem determinant_pair_of_gram_return (G U : Matrix n n ℂ)
    (hG : G.det ≠ 0) (hgram : U.conjTranspose * G * U = G) :
    star U.det * U.det = 1 := by
  have hd := congrArg Matrix.det hgram
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hd
  apply mul_right_cancel₀ hG
  calc
    (star U.det * U.det) * G.det = star U.det * G.det * U.det := by ring
    _ = G.det := hd
    _ = 1 * G.det := (one_mul _).symm

section ActualOutput

variable {Kernel State : Type*} [Zero Kernel]

omit [DecidableEq n] in
/-- Equality of actual first components supplies Gram return once that first
component's evaluated construction formula has been computed. The evaluator
can be an existing kernel evaluation on a finite frame. -/
-- Review role: BRIDGE | HermitianVolumeConnections.gram_return_of_exact_output
theorem gram_return_of_exact_output (P : ClosureProposal Kernel State)
    (evaluate : Kernel → Matrix n n ℂ) (U : Matrix n n ℂ)
    {s next returnedNext : State} {k : Kernel}
    (hout : P.action s = some (k, next))
    (hformula : evaluate k = U.conjTranspose * evaluate P.kernel * U)
    (hexact : P.ExactReturn s returnedNext) :
    U.conjTranspose * evaluate P.kernel * U = evaluate P.kernel := by
  have hk : k = P.kernel :=
    congrArg Prod.fst (Option.some.inj (hout.symm.trans hexact))
  exact hformula.symm.trans (congrArg evaluate hk)

/-- The datum's exact kernel return implies modulus one on the same
nondegenerate evaluated Gram matrix, without a determinant-output premise. -/
-- Review role: BRIDGE | HermitianVolumeConnections.determinant_pair_of_exact_output
theorem determinant_pair_of_exact_output (P : ClosureProposal Kernel State)
    (evaluate : Kernel → Matrix n n ℂ) (U : Matrix n n ℂ)
    (hG : (evaluate P.kernel).det ≠ 0)
    {s next returnedNext : State} {k : Kernel}
    (hout : P.action s = some (k, next))
    (hformula : evaluate k = U.conjTranspose * evaluate P.kernel * U)
    (hexact : P.ExactReturn s returnedNext) :
    star U.det * U.det = 1 :=
  determinant_pair_of_gram_return _ U hG
    (gram_return_of_exact_output P evaluate U hout hformula hexact)

/-- The reproductive branch already supplies the exact return. -/
-- Review role: BRIDGE | HermitianVolumeConnections.determinant_pair_of_admitted_output
theorem determinant_pair_of_admitted_output (P : ClosureProposal Kernel State)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (evaluate : Kernel → Matrix n n ℂ) (U : Matrix n n ℂ)
    (hG : (evaluate P.kernel).det ≠ 0)
    {s next : State} {k : Kernel} (hs : D.admitted s)
    (hout : P.action s = some (k, next))
    (hformula : evaluate k = U.conjTranspose * evaluate P.kernel * U) :
    star U.det * U.det = 1 := by
  obtain ⟨returnedNext, hnext⟩ := B.continues hs
  exact determinant_pair_of_exact_output P evaluate U hG hout hformula hnext.2.1

/-- A singular calculated Gram return cannot occur on the same reproductive
branch. This detects a genuine evaluated-kernel defect, not merely a phase. -/
-- Review role: BRIDGE | HermitianVolumeConnections.singular_output_excludes_admission
theorem singular_output_excludes_admission (P : ClosureProposal Kernel State)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (evaluate : Kernel → Matrix n n ℂ) (U : Matrix n n ℂ)
    (hG : (evaluate P.kernel).det ≠ 0) (hU : U.det = 0)
    {s next : State} {k : Kernel}
    (hout : P.action s = some (k, next))
    (hformula : evaluate k = U.conjTranspose * evaluate P.kernel * U) :
    ¬ D.admitted s := by
  intro hs
  have h := determinant_pair_of_admitted_output P D B evaluate U hG hs hout hformula
  rw [hU, star_zero, zero_mul] at h
  exact zero_ne_one h

end ActualOutput

/-- For the calculated common Euler family, exact Gram return at the quarter
turn already rules out every additional direction. -/
-- Review role: ALTERNATIVE | HermitianVolumeConnections.dimension_two_of_euler_gram_return
theorem dimension_two_of_euler_gram_return (m : ℕ)
    (G : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hG : G.det ≠ 0)
    (hgram : (DeterminantEulerReturn.euler m (Real.pi / 2)).conjTranspose * G *
      DeterminantEulerReturn.euler m (Real.pi / 2) = G) : m + 2 = 2 := by
  cases m with
  | zero => rfl
  | succ m =>
    have h := determinant_pair_of_gram_return G _ hG hgram
    rw [DeterminantEulerReturn.quarter_return_zero, star_zero, zero_mul] at h
    exact False.elim (zero_ne_one h)

/-- The dimension test for one actual admitted quarter-return event. The
kernel evaluator is reused on both components; no state equality is imposed.
The formula identifies this Euler family with this event, explicitly. -/
-- Review role: ALTERNATIVE | HermitianVolumeConnections.dimension_two_of_actual_euler_return
theorem dimension_two_of_actual_euler_return {Kernel State : Type*} [Zero Kernel]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (m : ℕ) (evaluate : Kernel → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (hG : (evaluate P.kernel).det ≠ 0)
    {s next : State} {k : Kernel} (hs : D.admitted s)
    (hout : P.action s = some (k, next))
    (hformula : evaluate k =
      (DeterminantEulerReturn.euler m (Real.pi / 2)).conjTranspose *
        evaluate P.kernel * DeterminantEulerReturn.euler m (Real.pi / 2)) : m + 2 = 2 := by
  obtain ⟨returnedNext, hnext⟩ := B.continues hs
  exact dimension_two_of_euler_gram_return m _ hG
    (gram_return_of_exact_output P evaluate _ hout hformula hnext.2.1)

/-- One directly computed higher-dimensional quarter return at an actual
future state excludes the initial admission. Existing recursive closure
supplies future admission; no repeated nondegeneracy or return law is added. -/
-- Review role: ALTERNATIVE | HermitianVolumeConnections.future_euler_defect_excludes_admission
theorem future_euler_defect_excludes_admission {Kernel State : Type*}
    [Zero Kernel] [Zero State]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (m : ℕ) (evaluate : Kernel → Matrix (Fin ((m + 1) + 2)) (Fin ((m + 1) + 2)) ℂ)
    (hG : (evaluate P.kernel).det ≠ 0)
    {s next : State} {k : Kernel} (j : ℕ)
    (hout : P.action (orbit P j s) = some (k, next))
    (hformula : evaluate k =
      (DeterminantEulerReturn.euler (m + 1) (Real.pi / 2)).conjTranspose *
        evaluate P.kernel * DeterminantEulerReturn.euler (m + 1) (Real.pi / 2)) :
    ¬ D.admitted s := by
  intro hs
  exact singular_output_excludes_admission P D B evaluate _ hG
    (DeterminantEulerReturn.quarter_return_zero m) hout hformula
    (orbit_admitted P D B hs j)

end Drk.FPL.HermitianVolumeConnections
