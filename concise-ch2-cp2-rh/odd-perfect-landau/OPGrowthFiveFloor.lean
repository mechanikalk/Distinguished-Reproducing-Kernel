import OPGrowthFiveDouble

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

/-- With k+1 = 2(i+1), a lower bound on p² compounds i times,
    leaving one copy of p. -/
theorem op_growth_five_floor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (vv : am_mul Q e o v v x) (pp : am_mul Q e o p p r)
    (dd : IntrinsicSum Q x x u) (vp : Within Q e o v p) (ur : Within Q e o u r)
    (pow : rpow_at Q e o p k a) (ke : IntrinsicSum Q k e j)
    (ih : IntrinsicSum Q i e h) (hh : IntrinsicSum Q h h j)
    (dv : rpow_at Q e o d i y) :
    ∃ b c, rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ rpow_at Q e o v k b ∧
      am_mul Q e o b y c ∧ Within Q e o c a := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have hx := count_mul w hv hv vv
  have hr := count_mul w hp.1 hp.1 pp
  have hi := rpow_count dv
  obtain ⟨l,ii⟩ := plus i i
  obtain ⟨m,im⟩ := plus i h
  have lm := bezout_translate w ih ii im
  have mk := rc_injective w (bezout_translate w ih (an_swap w im) hh) ke am_refl
  have lk := (ag_rows w am_refl am_refl mk).mp lm
  obtain ⟨s,_,ps,_⟩ := rpow_total w (cd_axis w hr) hi
  have ps' := op_iterated_power w (rpow_succ (rpow_one w (cd_axis w hp.1)) two pp)
    ps ((ri_double w two).mpr ii)
  have sa := (rpow_step w ps' lk).mp pow
  obtain ⟨hs,n,hn,pn,ns⟩ := op_growth_three_floor w (count_add w hx hx dd) hr ur ps
  obtain ⟨q,_,pq,_⟩ := rpow_total w (cd_axis w hx) hi
  have yq := (rpow_product w ((ri_double w two).mpr dd) dv pq).mp pn
  have vq := op_iterated_power w (rpow_succ (rpow_one w (cd_axis w hv)) two vv)
    pq ((ri_double w two).mpr ii)
  have live : rc_count Q e o q ∧ ¬ SameRow Q q o := by
    refine rpow_induct vq (fun _ z => rc_count Q e o z ∧ ¬ SameRow Q z o) ?_ ?_
    · exact fun _ _ _ ze => ⟨count_move w (count_one w) (am_rev ze),
        fun zo => am_one_live w (am_trans (am_rev ze) zo)⟩
    exact fun _ _ _ _ _ h' _ prod =>
      ⟨count_mul w hv h'.1 prod,aq_live w prod nv h'.2⟩
  obtain ⟨b,hb,vb⟩ := cd_mul w hv live.1
  obtain ⟨c,_,vc⟩ := cd_mul w hv hn
  have bc := am_compose w vb (aq_comm w yq (cd_axis w live.1)) vc
  exact ⟨b,c,hb,aq_live w vb nv live.2,rpow_succ vq lk vb,bc,op_mul_limits w hp.1 hn vp ns vc sa⟩

#print axioms op_growth_five_floor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
