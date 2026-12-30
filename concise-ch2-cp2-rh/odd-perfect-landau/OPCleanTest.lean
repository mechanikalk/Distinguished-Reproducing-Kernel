import OPShareLimit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- No square of a prime divides the given count. -/
def OPClean (Q : X → X → Prop) (e o q : X) : Prop :=
  ∀ c s, CountPrime Q e o c → am_mul Q e o c c s → ¬ CountDvd Q e o s q

/-- The bounded prime-power search at exponent two either
    supplies a square divisor or rules out all such divisors. -/
theorem op_clean_decide (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) :
    (∃ c s, CountPrime Q e o c ∧ am_mul Q e o c c s ∧ CountDvd Q e o s q) ∨
      OPClean Q e o q := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  rcases op_power_search w hq nq (rc_succ (count_one w) two) (roc_live w (count_one w) two)
    with ⟨c,s,hc,pow,sq⟩|none
  · exact .inl ⟨c,s,hc,(rpow_step w (rpow_one w (cd_axis w hc.1)) two).mp pow,sq⟩
  exact .inr (fun c s hc cc sq =>
    none ⟨c,s,hc,rpow_succ (rpow_one w (cd_axis w hc.1)) two cc,sq⟩)

/-- Adjoining a prime absent from the residual preserves the test.
    Its own square would put the prime back in the residual. -/
theorem op_clean_norm (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q)
    (pq : am_mul Q e o p q n) (miss : ¬ CountDvd Q e o p q) :
    OPClean Q e o q ↔ OPClean Q e o n := by
  constructor
  · intro clean c s hc cc sn
    rcases hs_row_cases w p c with pc|diff
    · exact miss (op_unscale w hp.2.1 hp.1 (am_move w cc (am_rev pc) (am_rev pc) am_refl) pq sn)
    obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
    have pow := rpow_succ (rpow_one w (cd_axis w hc.1)) two cc
    exact clean c s hc cc (op_power_cancel w hc pow hp.1 hq (op_distinct_free w hp hc diff) pq sn)
  exact fun clean c s hc cc sq =>
    clean c s hc cc (cd_trans w sq ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩)

#print axioms OPClean
#print axioms op_clean_decide
#print axioms op_clean_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
