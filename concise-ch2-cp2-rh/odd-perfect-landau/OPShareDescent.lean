import OPSharePart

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


/-- A nonunit share costs at least one doubling. Once the
    multiplier has been removed, the remaining reading is pure.
    A single removed power suffices for k ≤ i + t·x when the
    original multiplier is nonunit. -/
theorem op_share_descent {A S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k A)
    (hv : rc_count Q e o v) (pv : ¬ CountDvd Q e o p v)
    (base : DivisorRead Q e o m c S) (va : am_mul Q e o v A S)
    (full : rpow_at Q e o d t z) (low : Within Q e o v z) :
    OPSharePart Q e o p k A m S v t := by
  refine rpow_induct full (fun t z => ∀ k A v m c S, rpow_at Q e o p k A →
    rc_count Q e o v → (¬ CountDvd Q e o p v) → DivisorRead Q e o m c S →
    am_mul Q e o v A S → Within Q e o v z → OPSharePart Q e o p k A m S v t)
    ?_ ?_ k A v m c S pow hv pv base va low
  · intro t z to' ze k A v m c S pow hv pv base va low
    obtain ⟨b,hb,be⟩ := (rc_cases hv).resolve_left fun vo => pv (cd_zero w hp.1 vo)
    have vz := within_trans w low ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ze⟩
    exact op_share_unit w pow base va (rc_null to') (count_bound_antisymm w vz ⟨b,hb,an_swap w be⟩)
  intro j t y z prev ih jt dy k A v m c S pow hv pv base va low
  have hj := rpow_count prev
  rcases hs_row_cases w v e with ve|ne
  · exact op_share_unit w pow base va (rc_succ hj jt) ve
  obtain ⟨q,i,Y,R,h,W,l,V,g,u,b,a,B,D',hq,ti,ni,qi,yr,free,power,rest,wv,hg,ng,ge,
    hu,pu,gu,ab,pb,pa,gB,uD,uy⟩ :=
    op_share_donor w two hp pow hv pv ne base va jt prev (rpow_succ prev jt dy) low
  obtain ⟨C,h',U,i',x,r,s,cr,read,ud,pi,hx,source,jx,ix,small,limit⟩ :=
    ih a D' u R l V pa hu pu rest uD uy
  have hr := (count_read_counts w rest.2).1
  have cm := cd_trans w cr ⟨Y,op_period_power_count w hq.1 qi,aq_comm w yr (cd_axis w hr)⟩
  have ua := cd_trans w ud ⟨B,op_period_power_count w hp.1 pb,(rpow_add_iff w pa pb ab).mp pow⟩
  have now : OPShareSource Q e o p m v b :=
    ⟨q,i,Y,h,W,g,B,hq,ti,ni,qi,power,hg,ng,ge,⟨u,hu,gu⟩,pb,gB⟩
  obtain ⟨y',hy',src,xy,by'⟩ := op_share_pick w hq qi hr yr free
    ⟨g,hg,aq_comm w gu (cd_axis w hu)⟩ (rpow_count pb) hx now source
  obtain ⟨r',s',ty,ir,ks⟩ := op_share_join w hj hy' xy by' jt ab jx ix small
  refine ⟨C,h',U,i',y',r',s',cm,read,ua,pi,hy',.inr src,ty,ir,ks,?_⟩
  intro z' d' mm cc big
  have hY := (count_read_counts w power.2).1
  have hV := (count_read_counts w rest.2).2.2
  obtain ⟨r'',rr⟩ := (an_group w).reversible.toProbeSum.total R R
  obtain ⟨n,_,yv⟩ := cd_mul w hY hV
  obtain ⟨m',_,yr'⟩ := cd_mul w hY (count_add w hr hr rr)
  have yz := am_move w yr' am_refl am_refl ((an_group w).single (ag_distrib w rr yr yr yr') mm)
  exact limit r'' d' rr cc (op_limit_cancel w hY power.1 hV (count_add w hr hr rr) yv yz
    (op_target_bound w hV (op_sum_bound w power) yv wv big))

#print axioms op_share_descent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
