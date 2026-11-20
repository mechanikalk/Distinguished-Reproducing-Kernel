import Drk.Papers.NoFreeParameters.GlobalReturnSuccessor

/-!
Paper extract: the dimension-variable kernel/action constructor and its
dimension-two realized branch. The constructor reads its carried kernel and
returns its pullback under the full tangent generator. All retained
definitions and proof bodies are unchanged.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.GlobalReturnSelection

open Drk.DRK KernelJetCarrier CommutatorSelection

abbrev Coordinate (m : ℕ) := Fin m → ℂ
abbrev Kernel (m : ℕ) := Coordinate m → Coordinate m → ℂ

variable (compact : Bool) (m : ℕ) (u v : Coordinate m)
variable {State : Type*} (kernelIn : State → Kernel m)
variable (extra : State → Prop) (next : State → State)

/-- The complete trace-corrected generator acts on this state's own kernel. -/
-- Review role: SUPPORT | GlobalReturnSelection.returnedKernel
def returnedKernel (s : State) : Kernel m :=
  fun z w => kernelIn s ((tangentGenerator u v).mulVec z)
    ((tangentGenerator u v).mulVec w)

private theorem canonical_nonzero : (kernel compact (m + 1) : Kernel m) ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  cases compact <;> norm_num [kernel, overlap] at h0

/-- One dimension-variable action, with arbitrary evolving whole-state content.
The returned kernel is calculated from the internal field, not hard-coded. -/
-- Review role: BRIDGE | GlobalReturnSelection.proposal
def proposal : ClosureProposal (Kernel m) State where
  kernel := kernel compact (m + 1)
  kernel_ne_zero := canonical_nonzero compact m
  properlyCarries := fun k s => kernelIn s = k ∧ extra s
  action := fun s => some (returnedKernel m u v kernelIn s, next s)

/-- The concrete CH2 successor is this constructor's dimension-two instance,
with exactly the same carried kernel, frame predicate and whole-state update. -/
-- Review role: BRIDGE | GlobalReturnSelection.ch2_proposal
theorem ch2_proposal (Index : Type*) (δ : ℂ) (ν : GlobalReturnSuccessor.Vec) :
    proposal compact 2 ν (CarriedAnchorFrame.companion δ ν)
      (GlobalReturnSuccessor.State.kernelIn (compact := compact) (Index := Index))
      GlobalReturnSuccessor.ValidFrame
      (GlobalReturnSuccessor.step compact Index δ ν) =
        GlobalReturnSuccessor.proposal compact Index δ ν := by
  rfl

/-- The surviving member has the already constructed nonempty recursive
branch; no existence of a higher-dimensional branch is assumed. -/
-- Review role: BRIDGE | GlobalReturnSelection.ch2_branch
theorem ch2_branch (Index : Type*) (δ : ℂ) (ν : GlobalReturnSuccessor.Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1) :
    ∃ D : (proposal compact 2 ν (CarriedAnchorFrame.companion δ ν)
      (GlobalReturnSuccessor.State.kernelIn (compact := compact) (Index := Index))
      GlobalReturnSuccessor.ValidFrame
      (GlobalReturnSuccessor.step compact Index δ ν)).AdmittedDomain,
      D.ReproductiveBranch := by
  rw [ch2_proposal]
  exact ⟨GlobalReturnSuccessor.domain compact Index δ ν hδ hν,
    GlobalReturnSuccessor.branch compact Index δ ν hδ hν⟩

end Drk.FPL.GlobalReturnSelection
