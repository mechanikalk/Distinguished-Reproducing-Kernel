import OPMinusHit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The reflected input r is odd, so its norm reaches at least 2p.
    With r = t+1 the norm is t²+2r. Cancelling 2r gives 2y ≤ t². -/
theorem op_reflection_gap (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s) (ps : CountDvd Q e o p s)
    (yr : IntrinsicSum Q y r p) (ht : rc_count Q e o t) (te : IntrinsicSum Q t e r)
    (tt : am_mul Q e o t t g) (ym : IntrinsicSum Q y y m) : Within Q e o m g := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hr := rc_succ ht te
  have no : ¬ CountDvd Q e o d r := fun dr => odd (cd_add w dy dr yr)
  obtain ⟨a,ha,rr⟩ := cd_mul w hr hr
  obtain ⟨b,ae⟩ := plus a e
  have pb := op_mirror w hp.1 hy hr yr yy ce rr ae ps
  have db := (op_square_odd w two hr no rr ae).1
  obtain ⟨l,pp⟩ := plus p p
  have lb := op_twice w hp.1 (roc_live w ha ae) pb (fun bp => odd (cd_move w db am_refl bp)) pp
  obtain ⟨v,_,tr⟩ := cd_mul w ht hr
  have gt := ag_distrib w te tt (am_one_right w (cd_axis w ht)) tr
  have vr := ad_right w (an_group w) te tr am_one_left rr
  obtain ⟨j,ve⟩ := plus v e
  have gr := az_rotate w gt te ve
  have rj := az_rotate w (an_swap w vr) ve ae
  obtain ⟨h,rh⟩ := plus r r
  have gh := az_rotate w gr rh (an_swap w rj)
  have mh := raq_medial w yr yr ym rh pp
  exact (op_shift w (an_swap w mh) (an_swap w gh)).mp lb

#print axioms op_reflection_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
