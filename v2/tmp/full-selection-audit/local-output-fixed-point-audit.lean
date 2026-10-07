import Drk.Papers.NoFreeParameters.RecursiveDefectSelection

/-!
Read-only-source audit: under the admitted-history assumptions already in
RecursiveDefectSelection, the supplied local output identity is equivalent to
local preservation of the explicit kernel by the tested matrix. This does not
derive either side independently from the recursive datum.
-/

noncomputable section
namespace Drk.FPL.RecursiveDefectSelectionAudit

open Drk.DRK Drk.DRK.RecursiveResponse
open KernelJetCarrier

variable {Kernel State : Type*} [Zero Kernel] [Zero State]

theorem local_output_iff_kernel_return
    {n : Type*} [Fintype n] [DecidableEq n]
    (P : ClosureProposal Kernel State)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (compact : Bool) (p : ℕ)
    (evaluate : Kernel → (n → ℂ) → (n → ℂ) → ℂ)
    (R : Matrix n n ℂ) (ε : ℝ)
    {s next : State} {k : Kernel}
    (hs : D.admitted s) (j : ℕ)
    (hout : P.action (orbit P j s) = some (k, next))
    (hmaintained : ∀ z w, ‖z‖ < ε → ‖w‖ < ε →
      evaluate P.kernel z w = kernel compact p z w) :
    (∀ z w, ‖z‖ < ε → ‖w‖ < ε →
      evaluate k z w =
        kernel compact p (R.mulVec z) (R.mulVec w)) ↔
    (∀ z w, ‖z‖ < ε → ‖w‖ < ε →
      kernel compact p (R.mulVec z) (R.mulVec w) =
        kernel compact p z w) := by
  have hk : k = P.kernel := congrArg Prod.fst
    (Option.some.inj
      (hout.symm.trans (orbit_output P D B hs j)))
  constructor
  · intro h z w hz hw
    exact (h z w hz hw).symm.trans (by
      rw [hk]
      exact hmaintained z w hz hw)
  · intro h z w hz hw
    rw [hk]
    exact (hmaintained z w hz hw).trans
      (h z w hz hw).symm

#print axioms local_output_iff_kernel_return

end Drk.FPL.RecursiveDefectSelectionAudit
