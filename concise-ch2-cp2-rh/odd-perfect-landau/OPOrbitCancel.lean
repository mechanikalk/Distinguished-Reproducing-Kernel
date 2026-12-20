import OPBalanceGrid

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

/-- Write r = 1+s. Removing t+u from the two sums leaves st ≡ su.
    If z missed s, cancellation would identify the two distinct
    representatives below z. -/
theorem op_orbit_cancel (w : rw_marked Q e o f M D P)
    (hz : CountPrime Q e o z) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (ht : rc_count Q e o t) (tz : Smaller Q e o t z)
    (hu : rc_count Q e o u) (uz : Smaller Q e o u z) (diff : ¬ SameRow Q t u)
    (tr : am_mul Q e o t r a) (ur : am_mul Q e o u r b)
    (tb : IntrinsicSum Q t b x) (ua : IntrinsicSum Q u a y)
    (xy : CongruentCount Q e o z x y) : CongruentCount Q e o z r e := by
  obtain ⟨s,hs,se⟩ := (rc_cases hr).resolve_left nr
  have es := an_swap w se
  rcases cd_decide w hz.1 hs with ⟨k,hk,zk⟩|miss
  · exact residue_symm (residue_add_multiple w (count_one w) hz.1 hz.2.1 hk zk es)
  have law := an_group w
  obtain ⟨i,hi,st⟩ := cd_mul w hs ht
  obtain ⟨j,hj,su⟩ := cd_mul w hs hu
  obtain ⟨v,tu⟩ := law.reversible.toProbeSum.total t u
  have ti := ad_right w law es am_one_left st (aq_comm w tr (cd_axis w hr))
  have uj := ad_right w law es am_one_left su (aq_comm w ur (cd_axis w hr))
  have vi := bezout_translate w ti (an_swap w tu) ua
  have vj := bezout_translate w uj tu tb
  have ij := op_residue_remove w hz.1 hz.2.1 hi hj (an_swap w vi) (an_swap w vj)
    (residue_symm xy)
  have same := op_residue_cancel w hz hs miss ht hu st su ij
  exact (diff (residue_small_eq w hz.1 ht hu tz uz same)).elim

#print axioms op_orbit_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
