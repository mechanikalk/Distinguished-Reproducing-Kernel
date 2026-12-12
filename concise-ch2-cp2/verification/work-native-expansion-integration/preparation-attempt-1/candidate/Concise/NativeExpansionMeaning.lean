import Concise.NativeExpansionCore
import Concise.NativeFiniteSumSemantics
import Concise.NativeAdjointKernelMeaning
import Drk.Papers.NoFreeParameters.GeneratedSectionPresentations

/-! Exact whole-section meaning of the arbitrary finite-sum problem. The
source expansion quantifier is retained, including all presentations of each
section. The old transported-expansion and pullback-section laws are not used. -/
noncomputable section
namespace Concise.NativeExpansionMeaning
open NativeGeometryCore NativeGeometrySemantics NativeFiniteSumSemantics
open NativeExpansionCore NativeAdjointKernelCore NativeKernelReturnCore
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.GeneratedSectionPresentations
open Drk.FPL.KernelJetCarrier Drk.FPL.KernelSectionTransport

def matrixOf (ρ : Nat → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![ρ 0, ρ 1; ρ 2, ρ 3]
def pointOf (ρ : Nat → ℂ) : Fin 2 → ℂ := ![ρ 4, ρ 5]
def labelOf (σ : Nat → ℂ) : Fin 2 → ℂ := ![σ 6, σ 7]

theorem eval_left (compact : Bool) (ρ σ : Nat → ℂ) :
    evalTerm (instantiate [6, 7, 8] ρ σ) (left compact) =
      σ 8 * kernel compact 3 (pointOf ρ) ((matrixOf ρ).mulVec (labelOf σ)) := by
  simp [left, coefficient, evalTerm, NativeEqualitySemantics.eval_kernel,
    movedLabel, NativeKernelReturnCore.overlap, mul0, mul1, u00, u01, u10, u11,
    z0, z1, w0, w1, instantiate, matrixOf, pointOf, labelOf,
    Drk.FPL.KernelJetCarrier.kernel, Drk.FPL.KernelJetCarrier.overlap,
    Fin.sum_univ_two, Matrix.mulVec, dotProduct]

theorem eval_right (compact : Bool) (ρ σ : Nat → ℂ) :
    evalTerm (instantiate [6, 7, 8] ρ σ) (right compact) =
      σ 8 * kernel compact 3 ((matrixOf ρ).conjTranspose.mulVec (pointOf ρ)) (labelOf σ) := by
  simp [right, coefficient, evalTerm, NativeEqualitySemantics.eval_kernel,
    movedArgument, NativeKernelReturnCore.overlap, adjoint0, adjoint1, u00, u01, u10, u11,
    z0, z1, w0, w1, instantiate, matrixOf, pointOf, labelOf,
    Drk.FPL.KernelJetCarrier.kernel, Drk.FPL.KernelJetCarrier.overlap,
    Fin.sum_univ_two, Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct]

def KernelStatement (compact : Bool) : Prop :=
  ∀ (U : Matrix (Fin 2) (Fin 2) ℂ) (z w : Fin 2 → ℂ),
    kernel compact 3 z (U.mulVec w) = kernel compact 3 (U.conjTranspose.mulVec z) w

def row (w : Fin 2 → ℂ) (c : ℂ) : Nat → ℂ
  | 6 => w 0
  | 7 => w 1
  | 8 => c
  | _ => 0

theorem problem_iff_kernel (compact : Bool) :
    HoldsProblem (problem compact) ↔ KernelStatement compact := by
  rw [holds_iff_matrices]
  constructor
  · intro h U z w
    have hs := h (NativeKernelReturnMeaning.valuation U z w)
      ⟨(by intro t ht; cases ht), (by intro e he; cases he)⟩ [row w 1]
    change evalTerm (instantiate [6, 7, 8] _ _) (left compact) + 0 =
      evalTerm (instantiate [6, 7, 8] _ _) (right compact) + 0 at hs
    rw [eval_left, eval_right] at hs
    have hm : matrixOf (NativeKernelReturnMeaning.valuation U z w) = U := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hz : pointOf (NativeKernelReturnMeaning.valuation U z w) = z := by
      ext i
      fin_cases i <;> rfl
    have hw : labelOf (row w 1) = w := by
      ext i
      fin_cases i <;> rfl
    simpa only [hm, hz, hw, show row w 1 8 = 1 from rfl, one_mul, add_zero] using hs
  · intro h ρ _ rows
    apply evalSum_congr
    intro σ
    dsimp only [problem]
    rw [eval_left, eval_right, h]

def FullStatement (compact : Bool) : Prop :=
  ∀ (U : Matrix (Fin 2) (Fin 2) ℂ) (f : sectionSpan compact) (p : Expansion compact f),
    Finsupp.linearCombination ℂ (fun w => kernelSection compact 3 (U.mulVec w)) p.val =
      pullback U (f : Section)

theorem full_of_kernel (compact : Bool) (h : KernelStatement compact) : FullStatement compact := by
  intro U f p
  funext z
  have hf := congrFun p.property (U.conjTranspose.mulVec z)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at hf ⊢
  change (∑ w ∈ p.val.support, p.val w * kernel compact 3 z (U.mulVec w)) =
    (f : Section) (U.conjTranspose.mulVec z)
  rw [← hf]
  apply Finset.sum_congr rfl
  intro w _
  exact congrArg (p.val w * ·) (h U z w)

theorem kernel_of_full (compact : Bool) (h : FullStatement compact) : KernelStatement compact := by
  classical
  intro U z w
  let f : sectionSpan compact :=
    ⟨kernelSection compact 3 w, Submodule.subset_span ⟨w, rfl⟩⟩
  let p : Expansion compact f :=
    ⟨Finsupp.single w 1, by simp only [Finsupp.linearCombination_single, one_smul]; rfl⟩
  have hs := congrFun (h U f p) z
  simpa [p, f, Finsupp.linearCombination_single, pullback, kernelSection] using hs

theorem problem_iff_full (compact : Bool) :
    HoldsProblem (problem compact) ↔ FullStatement compact :=
  (problem_iff_kernel compact).trans ⟨full_of_kernel compact, kernel_of_full compact⟩

theorem full_of_accepted (compact : Bool) (proof : NativeEqualityCore.Proof)
    (h : NativeFiniteSumCore.check proof (problem compact) = true) : FullStatement compact :=
  (problem_iff_full compact).1 (NativeFiniteSumSemantics.check_sound proof _ h)

end Concise.NativeExpansionMeaning
