import OPFifthPlusGap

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

/-- For x+r = 2x² the square gap gives 4x³+r² = x²+4x⁴.
    Adding 3x²+4 and cancelling 4x³ leaves the same row as
    the sum of 4x and four copies of the proposed factor. -/
theorem op_fifth_minus_identity {C A K W H R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (xa : am_mul Q e o x a b) (xb : am_mul Q e o x b c)
    (ac : IntrinsicSum Q a c i) (bc : IntrinsicSum Q x b j)
    (ie : IntrinsicSum Q i e g) (gap : IntrinsicSum Q C j g)
    (da : am_mul Q e o d a A) (hr : rc_count Q e o r)
    (xr : IntrinsicSum Q x r A) (rr : am_mul Q e o r r R)
    (ta : am_mul Q e o t a h) (hk : IntrinsicSum Q h l K)
    (lx : am_mul Q e o l x W) (lc' : am_mul Q e o l C H) :
    ∃ u, IntrinsicSum Q R K u ∧ IntrinsicSum Q W H u := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have dd := op_four w two three four
  have ha := count_mul w hx hx xx
  have hb := count_mul w hx ha xa
  have hc := count_mul w hx hb xb
  have hi := count_add w ha hc ac
  have hA := count_mul w hd ha da
  obtain ⟨B,_,lb⟩ := cd_mul w hl hb
  obtain ⟨D',_,lc⟩ := cd_mul w hl hc
  obtain ⟨s,_,db⟩ := cd_mul w hd hb
  have ax := am_compose w da (aq_comm w xa (cd_axis w ha)) db
  have twice := (ri_double w two).mp (op_reassociate w dd db lb)
  have aa := aq_quad w dd (am_compose w xx xa xb) da da lc
  obtain ⟨z,az⟩ := plus a D'
  have br := op_grid_square_gap w hx hA hr xr rr xx aa
    (aq_comm w ax (cd_axis w hx)) twice az
  obtain ⟨p,_,la⟩ := cd_mul w hl ha
  obtain ⟨q,_,li⟩ := cd_mul w hl hi
  obtain ⟨v,_,lg⟩ := cd_mul w hl (rc_succ hi ie)
  have ap := ad_right w law (an_swap w four) am_one_left ta la
  have pq := ag_distrib w ac la lc li
  have zh := bezout_translate w ap (an_swap w az) (an_swap w pq)
  have zk := az_rotate w zh hk (ag_distrib w ie li (am_one_right w (cd_axis w hl)) lg)
  obtain ⟨u,rk⟩ := plus R K
  have bu := az_rotate w br rk zk
  obtain ⟨n,_,lj⟩ := cd_mul w hl (count_add w hx hb bc)
  obtain ⟨m,wh⟩ := plus W H
  have bn := an_swap w (ag_distrib w bc lx lb lj)
  have nv := an_swap w (ag_distrib w gap lc' lj lg)
  exact ⟨u,rk,(ag_rows w am_refl am_refl (law.cancel (az_rotate w bn wh nv) bu am_refl)).mp wh⟩

#print axioms op_fifth_minus_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
