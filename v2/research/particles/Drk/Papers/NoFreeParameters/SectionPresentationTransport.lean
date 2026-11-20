import Drk.Papers.NoFreeParameters.SymmetricCandidateStates
import Drk.Papers.NoFreeParameters.KernelSectionTransport
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Paper-support slice; retained declaration bodies are unchanged. -/
noncomputable section
namespace Drk.FPL.SectionPresentationTransport
open Matrix KernelJetCarrier KernelSectionTransport SymmetricCandidateStates
variable {n : ℕ}
/-- Every finite expansion of a carried section in the selected signed kernel. -/
-- Review role: SUPPORT | SectionPresentationTransport.Expansion
def Expansion (compact : Bool) (p : ℕ) (f : Section n) :=
  {c : Vec n →₀ ℂ // Finsupp.linearCombination ℂ (kernelSection compact p) c = f}

/-- Label transport is exactly pullback of the expanded section. -/
-- Review role: BRIDGE | SectionPresentationTransport.transported_expansion
theorem transported_expansion (compact : Bool) (p : ℕ)
    (U : Matrix (Fin n) (Fin n) ℂ) (f : Section n) (e : Expansion compact p f) :
    Finsupp.linearCombination ℂ (fun w => kernelSection compact p (U.mulVec w)) e.val =
      pullback U f := by
  have he : (fun w => kernelSection compact p (U.mulVec w)) =
      (fun w => pullback U (kernelSection compact p w)) := by
    funext w
    exact (pullback_section compact p U w).symm
  rw [he]
  exact ((pullback U).map_finsupp_linearCombination e.val).symm.trans
    (congrArg (pullback U) e.property)

/-- Evaluate an allowed expansion by the common finite label action. -/
-- Review role: SUPPORT | SectionPresentationTransport.evaluate
def evaluate (compact : Bool) (p : ℕ) (F : Matrix (Fin n) (Fin n) ℂ)
    (f : Section n) (e : Expansion compact p f) : Section n :=
  Finsupp.linearCombination ℂ (fun w => kernelSection compact p (F.mulVec w)) e.val

/-- Evaluation is independent of the expansion of the carried section. -/
-- Review role: BRIDGE | SectionPresentationTransport.evaluate_eq_pullback
theorem evaluate_eq_pullback (compact : Bool) (p : ℕ)
    (F : Matrix (Fin n) (Fin n) ℂ) (f : Section n) (e : Expansion compact p f) :
    evaluate compact p F f e = pullback F f :=
  transported_expansion compact p F f e

end Drk.FPL.SectionPresentationTransport
