import Drk.Papers.NoFreeParameters.ReproductiveSpecificationSymmetry
import Drk.Papers.NoFreeParameters.CarriedFrameEquivalence

/-!
Uniqueness of the implemented reproductive rule on its admitted states, and
of its whole history from a fixed input. These statements use the complete
generating specification, including every indexed section. They do not assert
that arbitrary proposals with a reproductive branch have the same successor.

The comparison histories initially have arbitrary returned kernels. Exact
kernel return and renewed admission are conclusions of the specification;
the whole state is allowed to evolve. All results retain the kernel sign.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ConstructedUniqueness

open GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ReproductiveSpecificationSymmetry ActualSuccessorCovariance
open CarriedFrameEquivalence

/-- Any rule satisfying the full specification agrees with the actual whole
output at every admitted input. Nothing is asserted off the admitted domain. -/
-- Review role: MAIN | ConstructedUniqueness.rule_eq_actual
theorem rule_eq_actual {compact : Bool} {Index : Type*}
    (F : State compact Index → Kernel × State compact Index)
    (hF : ∀ s, GluedAdmitted compact Index s → Specification s (F s))
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    F s = (gluedKernel compact Index s, (gluedProposal compact Index).successor s) :=
  output_unique (hF s hs) (actual_output_satisfies hs)

/-- Existence and uniqueness of the complete reproductive rule on the same
admitted subtype. This is not uniqueness of a chosen presentation expansion. -/
-- Review role: MAIN | ConstructedUniqueness.exists_unique_rule
theorem exists_unique_rule (compact : Bool) (Index : Type*) :
    ∃! F : {s : State compact Index // GluedAdmitted compact Index s} →
        Kernel × State compact Index,
      ∀ s, Specification s.val (F s) := by
  refine ⟨fun s => (gluedKernel compact Index s.val,
    (gluedProposal compact Index).successor s.val), ?_, ?_⟩
  · intro s
    exact actual_output_satisfies s.property
  · intro F hF
    funext s
    exact output_unique (hF s) (actual_output_satisfies s.property)

/-- Any specified history has the maintained kernel at every event, and all
of its states remain admitted. Neither conclusion is an extra history input. -/
-- Review role: BRIDGE | ConstructedUniqueness.history_kernel_and_admission
theorem history_kernel_and_admission {compact : Bool} {Index : Type*}
    (history : ℕ → State compact Index) (returned : ℕ → Kernel)
    (hstep : ∀ n, Specification (history n) (returned n, history (n + 1))) (n : ℕ) :
    returned n = kernel compact 3 ∧ GluedAdmitted compact Index (history n) :=
  ⟨(exact_return_and_admission (hstep n)).1, (hstep n).1⟩

/-- Successive whole outputs, not merely kernel readouts, are forced by
recursion. The proposed returned-kernel sequence is allowed to be arbitrary. -/
-- Review role: MAIN | ConstructedUniqueness.history_eq_iterates
theorem history_eq_iterates {compact : Bool} {Index : Type*}
    {s : State compact Index} (history : ℕ → State compact Index)
    (returned : ℕ → Kernel) (hzero : history 0 = s)
    (hstep : ∀ n, Specification (history n) (returned n, history (n + 1)))
    (n : ℕ) : history n = ((gluedProposal compact Index).successor^[n]) s := by
  induction n with
  | zero => exact hzero
  | succ n ih =>
    have hout := congrArg Prod.snd
      (output_unique (hstep n) (actual_output_satisfies (hstep n).1))
    change history (n + 1) = _
    rw [Function.iterate_succ_apply', ← ih]
    exact hout

/-- Two specified histories with the same initial state agree in both the
entire state sequence and every returned kernel. -/
-- Review role: MAIN | ConstructedUniqueness.histories_unique
theorem histories_unique {compact : Bool} {Index : Type*}
    (history other : ℕ → State compact Index) (returned otherReturned : ℕ → Kernel)
    (hzero : history 0 = other 0)
    (hstep : ∀ n, Specification (history n) (returned n, history (n + 1)))
    (hother : ∀ n, Specification (other n) (otherReturned n, other (n + 1))) :
    history = other ∧ returned = otherReturned := by
  constructor
  · funext n
    exact (history_eq_iterates history returned hzero hstep n).trans
      (history_eq_iterates other otherReturned rfl hother n).symm
  · funext n
    exact (history_kernel_and_admission history returned hstep n).1.trans
      (history_kernel_and_admission other otherReturned hother n).1.symm

/-- The full recursive solution consists of its state history and returned
kernel history. There is exactly one such solution for each admitted input. -/
-- Review role: MAIN | ConstructedUniqueness.exists_unique_history
theorem exists_unique_history {compact : Bool} {Index : Type*}
    (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    ∃! h : (ℕ → State compact Index) × (ℕ → Kernel),
      h.1 0 = s ∧ ∀ n, Specification (h.1 n) (h.2 n, h.1 (n + 1)) := by
  let history := fun n => ((gluedProposal compact Index).successor^[n]) s
  have hstep : ∀ n, Specification (history n) (kernel compact 3, history (n + 1)) := by
    intro n
    apply (specification_iff_actual_output _ _).mpr
    exact ⟨DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs n,
      DRK.RecursiveResponse.orbit_output (gluedProposal compact Index)
        (gluedDomain compact Index) (glued_branch compact Index) hs n⟩
  refine ⟨(history, fun _ => kernel compact 3), ⟨rfl, hstep⟩, ?_⟩
  intro h hh
  have he := histories_unique h.1 history h.2 (fun _ => kernel compact 3) hh.1 hh.2 hstep
  exact Prod.ext he.1 he.2

/-- Coordinate transport of the complete initial state determines transport
of every later specified state. Matching only anchors would not suffice. -/
-- Review role: MAIN | ConstructedUniqueness.histories_transport
theorem histories_transport {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (history other : ℕ → State compact Index) (returned otherReturned : ℕ → Kernel)
    (hzero : other 0 = transportState compact Index U (history 0))
    (hstep : ∀ n, Specification (history n) (returned n, history (n + 1)))
    (hother : ∀ n, Specification (other n) (otherReturned n, other (n + 1))) (n : ℕ) :
    other n = transportState compact Index U (history n) := by
  rw [history_eq_iterates other otherReturned hzero hother n,
    history_covariant_of_specification U hU (hstep 0).1 n,
    ← history_eq_iterates history returned rfl hstep n]

private theorem state_eq {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hk : s.kernelIn = t.kernelIn) (hp : s.phase = t.phase)
    (hd : s.direction = t.direction) (hc : s.content = t.content) : s = t := by
  cases s
  cases t
  cases hk
  cases hp
  cases hd
  cases hc
  rfl

/-- The uniquely computed frame change identifies whole admitted states
exactly when it also transports every indexed section. Frame data alone do
not erase or identify different carried section content. -/
-- Review role: MAIN | ConstructedUniqueness.state_eq_frame_transport_iff
theorem state_eq_frame_transport_iff {compact : Bool} {Index : Type*}
    {s t : State compact Index} (hs : GluedAdmitted compact Index s)
    (ht : GluedAdmitted compact Index t) :
    let U := coordinateChange s.phase s.direction t.phase t.direction
    t = transportState compact Index U s ↔
      ∀ i, t.content i = sectionTransport compact U (s.content i) := by
  dsimp only
  constructor
  · intro he i
    exact congrArg (fun x : State compact Index => x.content i) he
  · intro hc
    have hU := coordinateChange_unitary hs.2.1 hs.2.2 ht.2.1 ht.2.2
    have ha := transportState_admitted compact Index _ hU hs
    apply state_eq (ht.1.trans ha.1.symm)
    · exact (coordinateChange_det hs.2.1 hs.2.2 ht.2.2).symm
    · exact (coordinateChange_anchor hs.2.1 hs.2.2).symm
    · exact funext hc

/-- Two specified histories whose input sections match under the unique
carried-frame change agree under that SAME matrix at every later event.
The returned kernels and renewed admission are supplied by the specification. -/
-- Review role: MAIN | ConstructedUniqueness.histories_frame_equivalent
theorem histories_frame_equivalent {compact : Bool} {Index : Type*}
    (history other : ℕ → State compact Index) (returned otherReturned : ℕ → Kernel)
    (hstep : ∀ n, Specification (history n) (returned n, history (n + 1)))
    (hother : ∀ n, Specification (other n) (otherReturned n, other (n + 1)))
    (hcontent : ∀ i, (other 0).content i = sectionTransport compact
      (coordinateChange (history 0).phase (history 0).direction
        (other 0).phase (other 0).direction) ((history 0).content i)) (n : ℕ) :
    other n = transportState compact Index
      (coordinateChange (history 0).phase (history 0).direction
        (other 0).phase (other 0).direction) (history n) := by
  have hs := (hstep 0).1
  have ht := (hother 0).1
  exact histories_transport _ (coordinateChange_unitary hs.2.1 hs.2.2 ht.2.1 ht.2.2)
    history other returned otherReturned
    ((state_eq_frame_transport_iff hs ht).mpr hcontent) hstep hother n

end Drk.FPL.ConstructedUniqueness
