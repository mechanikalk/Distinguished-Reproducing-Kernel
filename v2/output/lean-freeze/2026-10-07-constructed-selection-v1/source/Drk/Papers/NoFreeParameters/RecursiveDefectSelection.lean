import Drk.Papers.DistinguishedReproducingKernel.History
import Drk.Papers.NoFreeParameters.BackwardReturnSelection
import Drk.Papers.NoFreeParameters.ReturnObstructionUnion

/-!
One calculated defect in one actual returned kernel excludes that history.
The readout need not be injective and the whole successor remains arbitrary.
The dimension endpoint uses a local evaluation formula at one actual future
output, rather than an identification of the whole-state update with a matrix.

The local output formula is still an explicit construction calculation. These
theorems do not claim that the abstract datum supplies a two-term return.
Branch exclusion uses actual admission or branch nonemptiness: a defective
unadmitted input does not exclude a different admitted branch.
-/

noncomputable section
namespace Drk.FPL.RecursiveDefectSelection

open Drk.DRK Drk.DRK.RecursiveResponse
open KernelJetCarrier BackwardReturnSelection
open Filter Topology

variable {Kernel State Value : Type*} [Zero Kernel]

/-- One unequal readout rules out exact return of this actual output.
Neither injectivity of the readout nor equality of whole successors is used. -/
-- Review role: BRIDGE | RecursiveDefectSelection.readout_defect_excludes_exact
theorem readout_defect_excludes_exact (P : ClosureProposal Kernel State)
    (readout : Kernel → Value) {s next : State} {k : Kernel}
    (hout : P.action s = some (k, next))
    (hdefect : readout k ≠ readout P.kernel) :
    ∀ returnedNext, ¬ P.ExactReturn s returnedNext := by
  intro returnedNext hexact
  have hk : k = P.kernel :=
    congrArg Prod.fst (Option.some.inj (hout.symm.trans hexact))
  exact hdefect (congrArg readout hk)

/-- A reproductive branch supplies exact return at each admitted input. -/
-- Review role: BRIDGE | RecursiveDefectSelection.output_defect_excludes_admission
theorem output_defect_excludes_admission (P : ClosureProposal Kernel State)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (readout : Kernel → Value) {s next : State} {k : Kernel}
    (hout : P.action s = some (k, next))
    (hdefect : readout k ≠ readout P.kernel) : ¬ D.admitted s := by
  intro hs
  obtain ⟨returnedNext, hnext⟩ := B.continues hs
  exact readout_defect_excludes_exact P readout hout hdefect returnedNext hnext.2.1

section Recursion

variable [Zero State]

/-- One computed future output defect excludes admission of the original
state, using the actual successor iteration of the same proposal. -/
-- Review role: BRIDGE | RecursiveDefectSelection.future_output_defect_excludes_admission
theorem future_output_defect_excludes_admission (P : ClosureProposal Kernel State)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (readout : Kernel → Value) {s next : State} {k : Kernel} (j : ℕ)
    (hout : P.action (orbit P j s) = some (k, next))
    (hdefect : readout k ≠ readout P.kernel) : ¬ D.admitted s := by
  intro hs
  exact output_defect_excludes_admission P D B readout hout hdefect
    (orbit_admitted P D B hs j)

/-- Unavoidable future defects exclude a branch. Its nonempty field supplies
an actual admitted input, avoiding an inference from an unadmitted test state. -/
-- Review role: ALTERNATIVE | RecursiveDefectSelection.unavoidable_defect_excludes_branch
theorem unavoidable_defect_excludes_branch (P : ClosureProposal Kernel State)
    (D : P.AdmittedDomain)
    (hdefect : ∀ s, D.admitted s → ∃ j k next, ∃ readout : Kernel → Value,
      P.action (orbit P j s) = some (k, next) ∧ readout k ≠ readout P.kernel) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨j, k, next, readout, hout, hne⟩ := hdefect s hs
  exact future_output_defect_excludes_admission P D B readout j hout hne hs

/-- Apply the union of the two general Gram obstructions to one actual future
output. The return matrix is arbitrary: no two-term formula, scalar Hermitian
part, single-pair factorization, dimension bound or C7 is requested.

The local evaluation formula must describe this output of this same action.
This theorem connects an already calculated obstruction to admission; it does
not assert that failure of a desired return form supplies an obstruction. -/
-- Review role: BRIDGE | RecursiveDefectSelection.future_parts_failure_excludes_admission
theorem future_parts_failure_excludes_admission
    {n : Type*} [Fintype n] [DecidableEq n]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (evaluate : Kernel → (n → ℂ) → (n → ℂ) → ℂ)
    (R : Matrix n n ℂ) (ε : ℝ) (hε : 0 < ε)
    {s next : State} {k : Kernel} (j : ℕ)
    (hout : P.action (orbit P j s) = some (k, next))
    (hmaintained : ∀ z w, ‖z‖ < ε → ‖w‖ < ε →
      evaluate P.kernel z w = kernel compact p z w)
    (houtput : ∀ z w, ‖z‖ < ε → ‖w‖ < ε →
      evaluate k z w = kernel compact p (R.mulVec z) (R.mulVec w))
    (hfailure :
      ReturnReconstruction.selfPart R * ReturnReconstruction.skewPart R ≠
        ReturnReconstruction.skewPart R * ReturnReconstruction.selfPart R ∨
      ReturnReconstruction.selfPart R * ReturnReconstruction.selfPart R -
        ReturnReconstruction.skewPart R * ReturnReconstruction.skewPart R ≠ 1) :
    ¬ D.admitted s := by
  obtain ⟨z, w, hz, hw, hdefect⟩ :=
    (ReturnObstructionUnion.local_kernel_defect_iff_parts_failure compact p hp R ε hε).mpr
      hfailure
  apply future_output_defect_excludes_admission P D B (fun l => evaluate l z w) j hout
  rw [houtput z w hz hw, hmaintained z w hz hw]
  exact hdefect

/-- Exact recursive admission simultaneously excludes both general Gram
obstructions for the actual computed return. This proves coupled constraints
on its own Hermitian and skew parts, not scalarity of either part. -/
-- Review role: BRIDGE | RecursiveDefectSelection.parts_constraints_of_admitted_future_output
theorem parts_constraints_of_admitted_future_output
    {n : Type*} [Fintype n] [DecidableEq n]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (evaluate : Kernel → (n → ℂ) → (n → ℂ) → ℂ)
    (R : Matrix n n ℂ) (ε : ℝ) (hε : 0 < ε)
    {s next : State} {k : Kernel} (hs : D.admitted s) (j : ℕ)
    (hout : P.action (orbit P j s) = some (k, next))
    (hmaintained : ∀ z w, ‖z‖ < ε → ‖w‖ < ε →
      evaluate P.kernel z w = kernel compact p z w)
    (houtput : ∀ z w, ‖z‖ < ε → ‖w‖ < ε →
      evaluate k z w = kernel compact p (R.mulVec z) (R.mulVec w)) :
    ReturnReconstruction.selfPart R * ReturnReconstruction.skewPart R =
      ReturnReconstruction.skewPart R * ReturnReconstruction.selfPart R ∧
    ReturnReconstruction.selfPart R * ReturnReconstruction.selfPart R -
      ReturnReconstruction.skewPart R * ReturnReconstruction.skewPart R = 1 := by
  constructor
  · by_contra hfailure
    exact future_parts_failure_excludes_admission P D B compact p hp evaluate R ε hε j
      hout hmaintained houtput (Or.inl hfailure) hs
  · by_contra hfailure
    exact future_parts_failure_excludes_admission P D B compact p hp evaluate R ε hε j
      hout hmaintained houtput (Or.inr hfailure) hs

/-- The higher-dimensional calculation supplies a defect inside any positive
test ball. Only this future output's evaluated formula on that ball is used;
the evaluation arguments are not required to be admitted whole states. -/
-- Review role: ALTERNATIVE | RecursiveDefectSelection.higher_dimension_future_local_defect
theorem higher_dimension_future_local_defect (P : ClosureProposal Kernel State)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (compact : Bool) (m : ℕ)
    (evaluate : Kernel → (Fin ((m + 1) + 2) → ℂ) → (Fin ((m + 1) + 2) → ℂ) → ℂ)
    (u v : Fin ((m + 1) + 2) → ℂ)
    (hne : CommutatorSelection.tangentGenerator u v ≠ 0)
    {a b : ℝ} (hb : b ≠ 0) (ε : ℝ) (hε : 0 < ε)
    {s next : State} {k : Kernel} (j : ℕ)
    (hout : P.action (orbit P j s) = some (k, next))
    (hmaintained : ∀ z w, ‖z‖ < ε → ‖w‖ < ε →
      evaluate P.kernel z w = kernel compact ((m + 1) + 3) z w)
    (houtput : ∀ z w, ‖z‖ < ε → ‖w‖ < ε →
      evaluate k z w = kernel compact ((m + 1) + 3)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec z)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec w)) :
    ¬ D.admitted s := by
  obtain ⟨z, w, hz, hw, hbad⟩ :=
    higher_dimension_local_kernel_defect compact m u v hne hb ε hε
  apply future_output_defect_excludes_admission P D B (fun l => evaluate l z w) j hout
  rw [houtput z w hz hw, hmaintained z w hz hw]
  exact hbad

/-- One admitted history and one calculated future output suffice to select
dimension two among n ≥ 2 for this specified return. The contradiction uses
one actual evaluated-kernel defect; it imposes no equation on the successor. -/
-- Review role: ALTERNATIVE | RecursiveDefectSelection.dimension_two_of_admitted_future_test
theorem dimension_two_of_admitted_future_test (P : ClosureProposal Kernel State)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (compact : Bool) (m : ℕ)
    (evaluate : Kernel → (Fin (m + 2) → ℂ) → (Fin (m + 2) → ℂ) → ℂ)
    (u v : Fin (m + 2) → ℂ)
    (hne : CommutatorSelection.tangentGenerator u v ≠ 0)
    {a b : ℝ} (hb : b ≠ 0) (ε : ℝ) (hε : 0 < ε)
    {s next : State} {k : Kernel} (hs : D.admitted s) (j : ℕ)
    (hout : P.action (orbit P j s) = some (k, next))
    (hmaintained : ∀ z w, ‖z‖ < ε → ‖w‖ < ε →
      evaluate P.kernel z w = kernel compact (m + 3) z w)
    (houtput : ∀ z w, ‖z‖ < ε → ‖w‖ < ε →
      evaluate k z w = kernel compact (m + 3)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec z)
        ((twoTerm (CommutatorSelection.tangentGenerator u v) a b).mulVec w)) :
    m + 2 = 2 := by
  cases m with
  | zero => rfl
  | succ m =>
    exact False.elim (higher_dimension_future_local_defect P D B compact m evaluate
      u v hne hb ε hε j hout hmaintained houtput hs)

/-- At the pure-generator return a=0, b=1, exactness itself rules out Q=0.
The same actual future-output test therefore needs no nonzero-Q premise. -/
-- Review role: ALTERNATIVE | RecursiveDefectSelection.dimension_two_of_admitted_quarter_test
theorem dimension_two_of_admitted_quarter_test (P : ClosureProposal Kernel State)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (compact : Bool) (m : ℕ)
    (evaluate : Kernel → (Fin (m + 2) → ℂ) → (Fin (m + 2) → ℂ) → ℂ)
    (u v : Fin (m + 2) → ℂ) (ε : ℝ) (hε : 0 < ε)
    {s next : State} {k : Kernel} (hs : D.admitted s) (j : ℕ)
    (hout : P.action (orbit P j s) = some (k, next))
    (hmaintained : ∀ z w, ‖z‖ < ε → ‖w‖ < ε →
      evaluate P.kernel z w = kernel compact (m + 3) z w)
    (houtput : ∀ z w, ‖z‖ < ε → ‖w‖ < ε →
      evaluate k z w = kernel compact (m + 3)
        ((CommutatorSelection.tangentGenerator u v).mulVec z)
        ((CommutatorSelection.tangentGenerator u v).mulVec w)) : m + 2 = 2 := by
  have hk : k = P.kernel := congrArg Prod.fst
    (Option.some.inj (hout.symm.trans (orbit_output P D B hs j)))
  have hreturn : ∀ᶠ z in 𝓝 (0 : Fin (m + 2) → ℂ),
      ∀ᶠ w in 𝓝 (0 : Fin (m + 2) → ℂ),
      kernel compact (m + 3) ((CommutatorSelection.tangentGenerator u v).mulVec z)
        ((CommutatorSelection.tangentGenerator u v).mulVec w) =
          kernel compact (m + 3) z w := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin (m + 2) → ℂ) hε] with z hz
    filter_upwards [Metric.ball_mem_nhds (0 : Fin (m + 2) → ℂ) hε] with w hw
    have hz' : ‖z‖ < ε := by simpa using hz
    have hw' : ‖w‖ < ε := by simpa using hw
    exact (houtput z w hz' hw').symm.trans (by
      rw [hk]
      exact hmaintained z w hz' hw')
  have hunitary := KernelReturnRigidity.unitary_of_local_kernel_return compact (m + 3)
    (by omega) (CommutatorSelection.tangentGenerator u v) hreturn
  have hne : CommutatorSelection.tangentGenerator u v ≠ 0 := by
    intro hz
    rw [hz, Matrix.conjTranspose_zero, zero_mul] at hunitary
    have he := congrArg (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ => M 0 0) hunitary
    norm_num at he
  apply dimension_two_of_admitted_future_test P D B compact m evaluate u v hne
    (a := 0) (b := 1) one_ne_zero ε hε hs j hout hmaintained
  simpa only [twoTerm, Complex.ofReal_zero, Complex.ofReal_one, zero_smul,
    one_smul, zero_add] using houtput

end Recursion
end Drk.FPL.RecursiveDefectSelection
