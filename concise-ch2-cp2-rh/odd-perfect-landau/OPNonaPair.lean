import OPNonaPairPower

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

/-- The smaller of two distinct mixed square readings bounds the other
    base from below by both its prime power and its original square. -/
theorem op_nona_pair {Y I Z H B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : CountPrime Q e o p) (pt : ¬ SameRow Q p t)
    (hq : CountPrime Q e o q) (qe : CongruentCount Q e o t q e)
    (qd : rpow_at Q e o q d x) (qq : am_mul Q e o q q x)
    (left : DivisorRead Q e o x i z)
    (ph : rpow_at Q e o p h b) (tb : am_mul Q e o t b z) (pz : CountDvd Q e o p z)
    (hy : CountPrime Q e o y) (ye : CongruentCount Q e o t y e)
    (yd : rpow_at Q e o y d Y) (yy : am_mul Q e o y y Y)
    (right : DivisorRead Q e o Y I Z)
    (pH : rpow_at Q e o p H B) (tB : am_mul Q e o t B Z)
    (qy : ¬ SameRow Q q y) (bB : CountDvd Q e o b B) :
    Within Q e o b y ∧ Within Q e o x y := by
  have ht := count_prime_three w two three
  have hb := op_period_power_count w hp.1 ph
  have hB := op_period_power_count w hp.1 pH
  have zZ := op_pair_dvd w hb hB (cd_self w ht.1) bB tb tB
  have nZ := aq_live w tB ht.2.1 (op_pow_live w hp.2.1 pH)
  have bound := divisor_within w (count_mul w ht.1 hb tb) nZ zZ
  have sy := (op_bound w hy.1 hq.1).resolve_left fun yq => by
    have comp := op_exact_monotone w hy hq yq yd qd right left
    exact qy (am_rev (comp.2 (roc_live w (count_one w) two)
      (count_bound_antisymm w comp.1 bound)))
  obtain ⟨m,qm,xm⟩ := op_nona_pair_terms w two hq qd qq left
  obtain ⟨n,yn,Yn⟩ := op_nona_pair_terms w two hy yd yy right
  have my := op_many_succ w sy qm
  obtain ⟨g,hg,ng,qg⟩ := sy
  obtain ⟨s,ys⟩ := (an_group w).reversible.toProbeSum.total y q
  obtain ⟨v,se⟩ := (an_group w).reversible.toProbeSum.total s e
  have hs := count_add w hy.1 hq.1 ys
  have hv := rc_succ hs se
  have ym := az_rotate w ys qm se
  obtain ⟨a,ha,gv⟩ := cd_mul w hg hv
  have za := op_nona_pair_difference w hq.1 hg hy.1 qg ys se qm yn qq yy xm Yn gv
  have bz : CountDvd Q e o b z := ⟨t,ht.1,aq_comm w tb (cd_axis w hb)⟩
  have ba := cd_diff w hb ha bz (cd_trans w bz zZ) za
  have zv := op_nona_pair_limit w two three hp pt hq.1 qe ye qq qm xm ph tb pz
    hg ng qg hv (roc_live w hs se) ym gv ba
  refine ⟨?_,(op_shift w (an_swap w xm) (an_swap w ym)).mp zv⟩
  obtain ⟨u,_,du⟩ := cd_mul w (rc_succ (count_one w) two) hy.1
  obtain ⟨r,_,tr⟩ := cd_mul w ht.1 hy.1
  have vu := (op_shift w ym ((ri_double w two).mp du)).mpr my
  have ur : Within Q e o u r := ⟨y,hy.1,ad_right w (an_group w) three du am_one_left tr⟩
  exact op_limit_cancel w ht.1 ht.2.1 hb hy.1 tb tr (within_trans w zv (within_trans w vu ur))

#print axioms op_nona_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
