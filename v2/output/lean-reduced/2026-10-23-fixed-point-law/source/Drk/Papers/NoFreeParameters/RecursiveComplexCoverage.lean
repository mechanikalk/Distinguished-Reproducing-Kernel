import Drk.Papers.NoFreeParameters.ActualReturnJetCoverage
import Drk.Papers.NoFreeParameters.ActualPresentationOperator
import Drk.Papers.NoFreeParameters.ActualPresentationNaturality
import Drk.Papers.NoFreeParameters.ActualStateTopology

/-! The realized recursive jet certificate used by the compact closure.
This paper slice retains the original proofs and removes independent balanced
return and noncollinear-marker alternatives. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.RecursiveComplexCoverage

open Drk.DRK Filter Topology Matrix KernelJetCarrier CommutatorSelection
open GlobalReturnSuccessor IntrinsicPhaseSuccessor CarriedAnchorFrame
open GeneratedSectionPresentations ActualPresentationOperator ActualPresentationNaturality
open ActualReturnJetCoverage
open scoped ActualStateTopology

/-- The existing glued action computes precisely the pair used in the finite
jet bridge. Its carriage, not a new output-derivative premise, supplies this. -/
-- Review role: BRIDGE | RecursiveComplexCoverage.glued_output_basis_jets
theorem glued_output_basis_jets {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    BasisJetLaw 2 3 (stateGenerator s) (gluedKernel compact Index s) :=
  constructed_output_basis_jets compact 2 s.direction
    (companion s.phase s.direction) State.kernelIn hs.1

/-- A proposal realizing the existing generated presentations has the same
complete actual output, not only the same successor readout. -/
-- Review role: BRIDGE | RecursiveComplexCoverage.actual_output_of_generated_limits
theorem actual_output_of_generated_limits (compact : Bool) (Index : Type*)
    (P : ClosureProposal Kernel (State compact Index))
    (hreal : Analytic.Realizes (presentations compact Index) atTop P)
    (s : State compact Index) :
    P.action s = some (gluedKernel compact Index s, P.successor s) := by
  rw [successor_of_generated_limits P hreal]
  exact (hreal _ _).mpr ((presentations_realize compact Index _ _).mp rfl)

/-- All data requested by the finite jet endpoint are calculated at every
event of this proposal's own history. The regenerated generator is the same
one retained from the initial state; the complete produced state also agrees. -/
-- Review role: MAIN | RecursiveComplexCoverage.realized_recursive_jet_certificate
theorem realized_recursive_jet_certificate (compact : Bool) (Index : Type*)
    (P : ClosureProposal Kernel (State compact Index))
    (hreal : Analytic.Realizes (presentations compact Index) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (n : ℕ) :
    let x := (P.successor^[n]) s
    P.action x = some (kernel compact 3, (P.successor^[n + 1]) s) ∧
      BasisJetLaw 2 3 (stateGenerator x) (gluedKernel compact Index x) ∧
      (∑ i, Complex.normSq (x.direction i) = 1) ∧
      (stateGenerator x).trace = 0 ∧
      stateGenerator x = stateGenerator s ∧
      stateGenerator x * stateGenerator x = -1 := by
  dsimp only
  have hsucc : P.successor = (gluedProposal compact Index).successor :=
    funext (successor_of_generated_limits P hreal)
  have hn : GluedAdmitted compact Index ((P.successor^[n]) s) := by
    rw [hsucc]
    exact RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs n
  have hout := actual_output_of_generated_limits compact Index P hreal ((P.successor^[n]) s)
  have hk : gluedKernel compact Index ((P.successor^[n]) s) = kernel compact 3 :=
    exact_kernel_return compact Index _ _ hn.2.1 hn.2.2 (own_sector compact Index hn)
  refine ⟨?_, glued_output_basis_jets hn, hn.2.2, ?_, ?_, ?_⟩
  · simpa only [hk, Function.iterate_succ_apply'] using hout
  · change (tangentGenerator _ (companion _ _)).trace = 0
    rw [tangentGenerator_eq_pairBlock, pairBlock_trace]
  · rw [hsucc]
    exact generatorReadout_orbit hs n
  · have hjets := glued_output_basis_jets hn
    have hu := unitary_of_exact_basis_jets compact 2 3 (by norm_num) _ _ hk hjets
    change (tangentGenerator _ _) * (tangentGenerator _ _) = -1
    change (tangentGenerator _ _).conjTranspose * tangentGenerator _ _ = 1 at hu
    rw [KernelJetGenerator.tangentGenerator_skew, neg_mul] at hu
    simpa using congrArg Neg.neg hu

end Drk.FPL.RecursiveComplexCoverage
