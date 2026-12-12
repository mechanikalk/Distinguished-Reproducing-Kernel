import Concise.NativeFrameKernelCore
import Concise.NativeEqualityProblemSemantics
import Concise.NativeCompanionMeaning
import Drk.Papers.NoFreeParameters.KernelJetCarrier

/-! Exact meaning of the full native frame-kernel problem. Only the carried
phase norm and direction norm are premises. The existing tangent generator is
expanded coordinate by coordinate, including its trace term. No historical
frame-unitarity or kernel-return theorem supplies the conclusion. Inversion is
the total complex operation, so no chart points are removed at poles. -/
noncomputable section
set_option maxRecDepth 20000
namespace Concise.NativeFrameKernelMeaning
open NativeGeometryCore NativeGeometrySemantics NativeIdealSemantics
open NativeFrameKernelCore

abbrev returnMatrix (δ : ℂ) (ν : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Drk.FPL.CommutatorSelection.tangentGenerator ν (Drk.FPL.CarriedAnchorFrame.companion δ ν)

def valuation (δ : ℂ) (ν z w : Fin 2 → ℂ) : Nat → ℂ
  | 0 => ν 0
  | 1 => ν 1
  | 2 => δ
  | 3 => z 0
  | 4 => z 1
  | 5 => w 0
  | 6 => w 1
  | _ => 0

theorem phase_unit_iff (δ : ℂ) : star δ * δ = 1 ↔ ‖δ‖ = 1 := by
  have h : star δ * δ = 1 ↔ Complex.normSq δ = 1 := by
    simpa using NativeCompanionMeaning.coordinate_unit_iff δ 0
  rw [h, Complex.normSq_eq_norm_sq]
  constructor
  · intro hs
    have hn := norm_nonneg δ
    nlinarith
  · intro hn
    rw [hn]
    norm_num

theorem premises_iff (δ : ℂ) (ν z w : Fin 2 → ℂ) :
    EqHolds (valuation δ ν z w) premises ↔
      (∑ i, Complex.normSq (ν i)) = 1 ∧ ‖δ‖ = 1 := by
  simpa [EqHolds, premises, phaseNorm, NativeCompanionCore.norm,
    NativeCompanionCore.a, NativeCompanionCore.b, NativeCompanionCore.delta,
    evalTerm, valuation, Fin.sum_univ_two, Complex.star_def] using
    and_congr (NativeCompanionMeaning.coordinate_unit_iff (ν 0) (ν 1)) (phase_unit_iff δ)

theorem eval_u00 (δ : ℂ) (ν z w : Fin 2 → ℂ) :
    evalTerm (valuation δ ν z w) u00 = returnMatrix δ ν 0 0 := by
  simp [u00, pair00, pair11, trace, NativeCompanionCore.sub,
    NativeCompanionCore.a, NativeCompanionCore.b, NativeCompanionCore.delta,
    NativeCompanionCore.first, NativeCompanionCore.second, evalTerm, valuation,
    returnMatrix, Drk.FPL.CommutatorSelection.tangentGenerator,
    Drk.FPL.CommutatorSelection.pairBlock, Drk.FPL.CarriedAnchorFrame.companion,
    Matrix.trace, Fin.sum_univ_two, sub_eq_add_neg]

theorem eval_u01 (δ : ℂ) (ν z w : Fin 2 → ℂ) :
    evalTerm (valuation δ ν z w) u01 = returnMatrix δ ν 0 1 := by
  simp [u01, pair01, NativeCompanionCore.sub,
    NativeCompanionCore.a, NativeCompanionCore.b, NativeCompanionCore.delta,
    NativeCompanionCore.first, NativeCompanionCore.second, evalTerm, valuation,
    returnMatrix, Drk.FPL.CommutatorSelection.tangentGenerator,
    Drk.FPL.CommutatorSelection.pairBlock, Drk.FPL.CarriedAnchorFrame.companion,
    Matrix.trace, Fin.sum_univ_two, sub_eq_add_neg]

theorem eval_u10 (δ : ℂ) (ν z w : Fin 2 → ℂ) :
    evalTerm (valuation δ ν z w) u10 = returnMatrix δ ν 1 0 := by
  simp [u10, pair10, NativeCompanionCore.sub,
    NativeCompanionCore.a, NativeCompanionCore.b, NativeCompanionCore.delta,
    NativeCompanionCore.first, NativeCompanionCore.second, evalTerm, valuation,
    returnMatrix, Drk.FPL.CommutatorSelection.tangentGenerator,
    Drk.FPL.CommutatorSelection.pairBlock, Drk.FPL.CarriedAnchorFrame.companion,
    Matrix.trace, Fin.sum_univ_two, sub_eq_add_neg]

theorem eval_u11 (δ : ℂ) (ν z w : Fin 2 → ℂ) :
    evalTerm (valuation δ ν z w) u11 = returnMatrix δ ν 1 1 := by
  simp [u11, pair00, pair11, trace, NativeCompanionCore.sub,
    NativeCompanionCore.a, NativeCompanionCore.b, NativeCompanionCore.delta,
    NativeCompanionCore.first, NativeCompanionCore.second, evalTerm, valuation,
    returnMatrix, Drk.FPL.CommutatorSelection.tangentGenerator,
    Drk.FPL.CommutatorSelection.pairBlock, Drk.FPL.CarriedAnchorFrame.companion,
    Matrix.trace, Fin.sum_univ_two, sub_eq_add_neg]

theorem eval_original (δ : ℂ) (ν z w : Fin 2 → ℂ) :
    evalTerm (valuation δ ν z w) original = Drk.FPL.KernelJetCarrier.overlap z w := by
  simp [original, NativeKernelReturnCore.overlap, z0, z1, w0, w1,
    evalTerm, valuation, Drk.FPL.KernelJetCarrier.overlap, Fin.sum_univ_two]

theorem eval_returned (δ : ℂ) (ν z w : Fin 2 → ℂ) :
    evalTerm (valuation δ ν z w) returned =
      Drk.FPL.KernelJetCarrier.overlap ((returnMatrix δ ν).mulVec z)
        ((returnMatrix δ ν).mulVec w) := by
  simp only [returned, NativeKernelReturnCore.overlap, mul0, mul1,
    evalTerm, eval_u00, eval_u01, eval_u10, eval_u11]
  simp [z0, z1, w0, w1, evalTerm, valuation,
    Drk.FPL.KernelJetCarrier.overlap, Fin.sum_univ_two, Matrix.mulVec, dotProduct]

theorem matrix_at_valuation_iff (compact : Bool) (δ : ℂ) (ν z w : Fin 2 → ℂ) :
    NativeEqualityProblemSemantics.evalMatrix (problem compact) (valuation δ ν z w) ↔
      ((∑ i, Complex.normSq (ν i)) = 1 → ‖δ‖ = 1 →
        Drk.FPL.KernelJetCarrier.kernel compact 3 ((returnMatrix δ ν).mulVec z)
          ((returnMatrix δ ν).mulVec w) = Drk.FPL.KernelJetCarrier.kernel compact 3 z w) := by
  simp [NativeEqualityProblemSemantics.evalMatrix, problem, ContextHolds,
    premises_iff, NativeEqualitySemantics.eval_kernel, eval_returned, eval_original,
    Drk.FPL.KernelJetCarrier.kernel]

def directionOf (ρ : Nat → ℂ) : Fin 2 → ℂ := ![ρ 0, ρ 1]
def firstPoint (ρ : Nat → ℂ) : Fin 2 → ℂ := ![ρ 3, ρ 4]
def secondPoint (ρ : Nat → ℂ) : Fin 2 → ℂ := ![ρ 5, ρ 6]

theorem matrix_realized (compact : Bool) (ρ : Nat → ℂ) :
    NativeEqualityProblemSemantics.evalMatrix (problem compact) ρ ↔
      NativeEqualityProblemSemantics.evalMatrix (problem compact)
        (valuation (ρ 2) (directionOf ρ) (firstPoint ρ) (secondPoint ρ)) := by
  cases compact <;> simp [NativeEqualityProblemSemantics.evalMatrix, problem, ContextHolds,
    EqHolds, premises, phaseNorm, returned, original, NativeEqualityCore.kernel,
    NativeEqualityCore.cube, NativeKernelReturnCore.overlap, mul0, mul1,
    u00, u01, u10, u11, pair00, pair01, pair10, pair11, trace,
    NativeCompanionCore.norm, NativeCompanionCore.sub, NativeCompanionCore.a,
    NativeCompanionCore.b, NativeCompanionCore.delta, NativeCompanionCore.first,
    NativeCompanionCore.second, z0, z1, w0, w1, evalTerm, valuation,
    directionOf, firstPoint, secondPoint]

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

/-- Equality of the entire two-point kernel, with no nonzero-denominator restriction. -/
def FullStatement (compact : Bool) : Prop :=
  ∀ (δ : ℂ) (ν : Fin 2 → ℂ), ‖δ‖ = 1 → (∑ i, Complex.normSq (ν i)) = 1 →
    (fun z w => Drk.FPL.KernelJetCarrier.kernel compact 3 ((returnMatrix δ ν).mulVec z)
      ((returnMatrix δ ν).mulVec w)) = Drk.FPL.KernelJetCarrier.kernel compact 3

theorem problem_iff_full (compact : Bool) :
    NativeEqualityProblemSemantics.HoldsProblem (problem compact) ↔ FullStatement compact := by
  rw [holds_iff_matrices]
  constructor
  · intro h δ ν hδ hν
    funext z w
    exact (matrix_at_valuation_iff compact δ ν z w).1 (h (valuation δ ν z w)) hν hδ
  · intro h ρ
    apply (matrix_realized compact ρ).2
    apply (matrix_at_valuation_iff compact _ _ _ _).2
    intro hν hδ
    exact congrFun (congrFun (h (ρ 2) (directionOf ρ) hδ hν) (firstPoint ρ)) (secondPoint ρ)

/-- Arbitrary accepted derivations supply the full statement; this theorem
never selects the distinguished frame certificate. -/
theorem full_of_accepted (compact : Bool) (proof : NativeEqualityCore.Proof)
    (h : NativeEqualityProblemCore.check proof (problem compact) = true) : FullStatement compact :=
  (problem_iff_full compact).1 (NativeEqualityProblemSemantics.check_sound proof _ h)

end Concise.NativeFrameKernelMeaning
