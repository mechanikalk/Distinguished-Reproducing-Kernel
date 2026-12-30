import OPNonaCap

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

/-- The product bound holds whichever of the two prime powers
    in the mixed readings divides the other. -/
theorem op_nona_upper {N A B U Z Y I H V C R G J K T L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (tt : am_mul Q e o t t N) (hp : CountPrime Q e o p) (dp : Within Q e o d p)
    (pt : ¬ SameRow Q p t) (pow : rpow_at Q e o p k A) (first : DivisorRead Q e o A a B)
    (na : am_mul Q e o N A U) (nb : am_mul Q e o N B u) (mm : IntrinsicSum Q m m u)
    (hq : CountPrime Q e o q) (qt : ¬ SameRow Q q t) (qe : CongruentCount Q e o t q e)
    (qd : rpow_at Q e o q d x) (qq : am_mul Q e o q q x)
    (left : DivisorRead Q e o x i z) (ph : rpow_at Q e o p h b)
    (tb : am_mul Q e o t b z) (pz : CountDvd Q e o p z)
    (hy : CountPrime Q e o y) (yt : ¬ SameRow Q y t) (ye : CongruentCount Q e o t y e)
    (yd : rpow_at Q e o y d Y) (yy : am_mul Q e o y y Y)
    (right : DivisorRead Q e o Y I Z) (pH : rpow_at Q e o p H v)
    (tv : am_mul Q e o t v Z) (pZ : CountDvd Q e o p Z)
    (qy : ¬ SameRow Q q y) (xY : am_mul Q e o x Y r)
    (rc : am_mul Q e o r C m) (zw : am_mul Q e o z Z R) (rv : am_mul Q e o R V U)
    (rest : DivisorRead Q e o C c V) (nc : CountDvd Q e o N C)
    (lc : am_mul Q e o l C L) (pg : am_mul Q e o p L G)
    (gg : am_mul Q e o G G J) (jg : am_mul Q e o J G K) (kh : am_mul Q e o K L T) :
    Within Q e o m T := by
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have hx := count_mul w hq.1 hq.1 qq
  have hY := count_mul w hy.1 hy.1 yy
  obtain ⟨hc,_,hv⟩ := count_read_counts w rest.2
  have hG := count_mul w hp.1 (count_mul w hl hc lc) pg
  have nr := aq_live w xY (aq_live w qq hq.2.1 hq.2.1) (aq_live w yy hy.2.1 hy.2.1)
  have rR := op_mul_limits w (count_read_counts w left.2).2.2 hY
    (op_sum_bound w left) (op_sum_bound w right) xY zw
  obtain ⟨j,cc⟩ := (an_group w).reversible.toProbeSum.total C C
  have vj := op_nona_residual w (count_mul w ht.1 ht.1 tt) first na nb mm
    (count_mul w hx hY xY) nr rR rc rv hc hv cc
  have cl : Within Q e o C L := divisor_within w hc (aq_live w lc (roc_live w ht.1 four) rest.1)
    ⟨l,hl,aq_comm w lc (cd_axis w hc)⟩
  rcases op_nona_order w hp ph pH with bv|vb
  · obtain ⟨by',xy⟩ := op_nona_pair w two three hp pt hq qe qd qq left ph tb pz
      hy ye yd yy right pH tv qy bv
    have yg := op_nona_side w two three four tt hp dp pow first na nb mm hy yt yy right
      (op_period_power_count w hp.1 ph) (op_pow_live w hp.2.1 ph) tb by' hx
      xY rc zw rv rest nc cc vj lc pg
    exact op_nona_cap w hx hy hG hc xy yy yg xY rc cl gg jg kh
  obtain ⟨vq,yq⟩ := op_nona_pair w two three hp pt hy ye yd yy right pH tv pZ
    hq qe qd qq left ph tb (fun eq => qy (am_rev eq)) vb
  have yx := aq_comm w xY (cd_axis w hY)
  have qg := op_nona_side w two three four tt hp dp pow first na nb mm hq qt qq left
    (op_period_power_count w hp.1 pH) (op_pow_live w hp.2.1 pH) tv vq hY
    yx rc (aq_comm w zw (cd_axis w (count_read_counts w right.2).2.2)) rv rest nc cc vj lc pg
  exact op_nona_cap w hY hq hG hc yq qq qg yx rc cl gg jg kh

#print axioms op_nona_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
