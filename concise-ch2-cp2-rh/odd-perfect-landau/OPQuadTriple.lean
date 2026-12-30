import OPInsideMotion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If a full power reads three times p, then three misses p+1.
    Under the contrary assumption p differs from three and the
    length-three test puts p in the unit class at three. -/
theorem op_quad_triple (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (ob : ¬ CountDvd Q e o d b) (hp : CountPrime Q e o p)
    (op' : ¬ CountDvd Q e o d p) (pt : am_mul Q e o p t b)
    (pe : IntrinsicSum Q p e q) : ¬ CountDvd Q e o t q := by
  intro tq
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have diff : ¬ SameRow Q p t := by
    intro eq
    have tp := cd_move w (cd_self w ht.1) am_refl (am_rev eq)
    obtain ⟨x,hx,tx⟩ := cd_diff w ht.1 one tp tq pe
    exact ht.2.2.1 (factor_one w ht.1 hx tx).1
  have dk := (cd_decide w hd (rpow_count pow)).resolve_right
    (fun miss => ob ((op_power_parity w two hr odd pow power).mpr miss))
  have tp := aq_comm w pt (cd_axis w ht.1)
  have kd := op_donor_three_dvd w two three hp op' diff hr pow power dk
    (rpow_one w (cd_axis w hp.1)) tp ⟨p,hp.1,tp⟩ (cd_self w (count_read_counts w power.2).2.2)
  have unit := op_period_prime_class w ht hp hr (rpow_move w pow am_refl kd am_refl) power
    three ⟨t,ht.1,pt⟩ diff
  have qd := residue_add_right w ht.1 ht.2.1 unit one pe two
  exact read_no_back w ⟨e,one,am_one_live w,three⟩
    (divisor_within w ht.1 (roc_live w one two) (residue_dvd_transport w ht.1 qd tq))

#print axioms op_quad_triple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
