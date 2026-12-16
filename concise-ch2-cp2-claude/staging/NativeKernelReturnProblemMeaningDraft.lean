import Concise.NativeKernelReturnProblemCore
import Concise.NativeEqualityProblemSemantics
import Concise.NativeKernelReturnMeaning

/-! The complete encoded conditional equation is equivalent to preservation
of the whole chart kernel for every unitary two-coordinate transformation. -/
noncomputable section
namespace Concise.NativeKernelReturnProblemMeaning
open NativeGeometrySemantics NativeIdealSemantics
open NativeKernelReturnCore NativeKernelReturnMeaning NativeKernelReturnProblemCore

theorem allParameters_self (indices : List Nat) (body : (Nat → ℂ) → Prop) (ρ : Nat → ℂ)
    (h : NativeUniquePairSemantics.allParameters indices body ρ) : body ρ := by
  induction indices generalizing ρ with
  | nil => exact h
  | cons i is ih =>
    have hi := ih (Function.update ρ i (ρ i)) (h (ρ i))
    simpa only [Function.update_eq_self] using hi

theorem holds_iff_matrices (p : NativeEqualityProblemCore.Problem) :
    NativeEqualityProblemSemantics.HoldsProblem p ↔
      ∀ ρ, NativeEqualityProblemSemantics.evalMatrix p ρ := by
  constructor
  · intro h ρ
    exact allParameters_self p.parameters _ ρ (h ρ)
  · intro h
    exact NativeUniquePairSemantics.allParameters_of_forall p.parameters _ h

theorem premises_iff_unitary (U : Matrix (Fin 2) (Fin 2) ℂ) (z w : Fin 2 → ℂ) :
    EqHolds (valuation U z w) premises ↔ U.conjTranspose * U = 1 := by
  constructor
  · intro h
    simp [EqHolds, premises, NativeKernelReturnCore.overlap, NativeGeometrySemantics.evalTerm,
      u00, u01, u10, u11, valuation] at h
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, mul_comm] using h.1
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, mul_comm] using h.2.2.1
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, mul_comm] using h.2.1
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, mul_comm] using h.2.2.2
  · intro h
    exact premises_of_unitary U h z w

theorem matrix_at_valuation_iff (compact : Bool) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (z w : Fin 2 → ℂ) :
    NativeEqualityProblemSemantics.evalMatrix (problem compact) (valuation U z w) ↔
      (U.conjTranspose * U = 1 →
        Drk.FPL.KernelJetCarrier.kernel compact 3 (U.mulVec z) (U.mulVec w) =
          Drk.FPL.KernelJetCarrier.kernel compact 3 z w) := by
  simp [NativeEqualityProblemSemantics.evalMatrix, problem, ContextHolds,
    premises_iff_unitary, NativeEqualitySemantics.eval_kernel, eval_returned, eval_original,
    Drk.FPL.KernelJetCarrier.kernel]

def matrixOf (ρ : Nat → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![ρ 0, ρ 1; ρ 2, ρ 3]
def firstPoint (ρ : Nat → ℂ) : Fin 2 → ℂ := ![ρ 4, ρ 5]
def secondPoint (ρ : Nat → ℂ) : Fin 2 → ℂ := ![ρ 6, ρ 7]

theorem matrix_realized (compact : Bool) (ρ : Nat → ℂ) :
    NativeEqualityProblemSemantics.evalMatrix (problem compact) ρ ↔
      NativeEqualityProblemSemantics.evalMatrix (problem compact)
        (valuation (matrixOf ρ) (firstPoint ρ) (secondPoint ρ)) := by
  cases compact <;> simp [NativeEqualityProblemSemantics.evalMatrix, problem, ContextHolds, EqHolds,
    premises, returned, original, NativeEqualityCore.kernel, NativeEqualityCore.cube,
    NativeKernelReturnCore.overlap, mul0, mul1, u00, u01, u10, u11, z0, z1, w0, w1,
    NativeGeometrySemantics.evalTerm, valuation, matrixOf, firstPoint, secondPoint]

def FullStatement (compact : Bool) : Prop :=
  ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U.conjTranspose * U = 1 →
    (fun z w => Drk.FPL.KernelJetCarrier.kernel compact 3 (U.mulVec z) (U.mulVec w)) =
      Drk.FPL.KernelJetCarrier.kernel compact 3

theorem problem_iff_full (compact : Bool) :
    NativeEqualityProblemSemantics.HoldsProblem (problem compact) ↔ FullStatement compact := by
  rw [holds_iff_matrices]
  constructor
  · intro h U hU
    funext z w
    exact (matrix_at_valuation_iff compact U z w).1 (h (valuation U z w)) hU
  · intro h ρ
    apply (matrix_realized compact ρ).2
    apply (matrix_at_valuation_iff compact _ _ _).2
    intro hU
    exact congrFun (congrFun (h (matrixOf ρ) hU) (firstPoint ρ)) (secondPoint ρ)

theorem full_of_accepted (compact : Bool) (proof : NativeEqualityCore.Proof)
    (h : NativeEqualityProblemCore.check proof (problem compact) = true) : FullStatement compact :=
  (problem_iff_full compact).1 (NativeEqualityProblemSemantics.check_sound proof _ h)

end Concise.NativeKernelReturnProblemMeaning
