import OPNonaResidual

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

/-- Apply the gap at the larger mixed square, with one copy
    of three removed from each complementary product. -/
theorem op_nona_side {N A B U X' Y W Z C V R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (tt : am_mul Q e o t t N) (hp : CountPrime Q e o p) (dp : Within Q e o d p)
    (pow : rpow_at Q e o p k A) (first : DivisorRead Q e o A h B)
    (na : am_mul Q e o N A U) (nb : am_mul Q e o N B z) (mm : IntrinsicSum Q m m z)
    (hy : CountPrime Q e o y) (yt : ¬ SameRow Q y t)
    (yy : am_mul Q e o y y Y) (right : DivisorRead Q e o Y i W)
    (hb : rc_count Q e o b) (bn : ¬ SameRow Q b o) (tb : am_mul Q e o t b Z)
    (by' : Within Q e o b y) (hq : rc_count Q e o X') (xy : am_mul Q e o X' Y r)
    (rc : am_mul Q e o r C m) (zw : am_mul Q e o Z W R) (rv : am_mul Q e o R V U)
    (rest : DivisorRead Q e o C c V) (nc : CountDvd Q e o N C)
    (cc : IntrinsicSum Q C C j) (vj : Within Q e o V j)
    (lc : am_mul Q e o l C g) (pg : am_mul Q e o p g a) : Within Q e o y a := by
  have ht := count_prime_three w two three
  have hN := count_mul w ht.1 ht.1 tt
  obtain ⟨hc,_,hv⟩ := count_read_counts w rest.2
  have hw := (count_read_counts w right.2).2.2
  have hB := (count_read_counts w first.2).2.2
  have ha := (count_read_counts w first.2).1
  obtain ⟨s,hs,bv⟩ := cd_mul w hb hv
  obtain ⟨u,_,ta⟩ := cd_mul w ht.1 ha
  obtain ⟨v,_,ws⟩ := cd_mul w hw hs
  obtain ⟨o',_,zv⟩ := cd_mul w (count_mul w ht.1 hb tb) hv
  have tv := op_nona_swap w hw ht.1 (op_reassociate w tb bv zv) ws
    (op_reassociate w (aq_comm w zw (cd_axis w hw)) zv rv)
  have wu := am_move w ws am_refl am_refl ((am_cancel w ht.2.1 tv (op_reassociate w tt ta na)).mpr am_refl)
  obtain ⟨P',_,bt⟩ := cd_mul w ht.1 hB
  have ym := cd_trans w (show CountDvd Q e o Y r from
    ⟨X',hq,aq_comm w xy (cd_axis w (count_mul w hy.1 hy.1 yy))⟩) ⟨C,hc,rc⟩
  have full := rpow_succ (rpow_one w (cd_axis w hy.1)) two yy
  have yb := op_power_cancel w hy full ht.1 (count_mul w ht.1 hB bt)
    (op_distinct_free w ht hy (fun ty => yt (am_rev ty))) (op_reassociate w tt bt nb)
    (cd_add w ym ym mm)
  obtain ⟨f',_,ps⟩ := cd_mul w hp.1 hs
  obtain ⟨D',nn⟩ := (an_group w).reversible.toProbeSum.total N N
  have vs := divisor_within w hv (aq_live w bv bn (divisor_prefix_live w hc rest.2 rest.1).2)
    ⟨b,hb,aq_comm w bv (cd_axis w hv)⟩
  have ns := within_trans w (divisor_within w hN rest.1 nc) (within_trans w (op_sum_bound w rest) vs)
  have low := op_mul_limits w hp.1 hN dp ns ((ri_double w two).mpr nn) ps
  obtain ⟨I,ff⟩ := (an_group w).reversible.toProbeSum.total f' f'
  have yi := op_sept_gap_limit w ht hp pow first hy full right hs bt yb wu ta ps tt nn low yy
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ ff
  exact op_nona_cancel w two three four hp.1 hy hc hv yy by' cc vj bv ps ff yi lc pg

#print axioms op_nona_side
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
