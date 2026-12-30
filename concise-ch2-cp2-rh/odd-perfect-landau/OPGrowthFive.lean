import OPGrowthFiveFloor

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

/-- At length j=k+1 the fifth-power comparison reduces to
    10·(5j)² < 2^(j/2−1), since 25²·2 ≤ p². -/
theorem op_growth_five (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pg : CongruentCount Q e o g p e) (pow : rpow_at Q e o p k a)
    (ke : IntrinsicSum Q k e j) (gg : am_mul Q e o g g v)
    (vj : CountDvd Q e o v j) (dj : CountDvd Q e o d j)
    (gj : am_mul Q e o g j m) (mm : am_mul Q e o m m n)
    (trip : rpow_at Q e o g j b) (bb : am_mul Q e o b b c)
    (cn : am_mul Q e o c n r) (rr : IntrinsicSum Q r r z)
    (ga : am_mul Q e o g a s) : Smaller Q e o z s := by
  have hd := rc_succ (count_one w) two
  have hg := op_five_prime w two three four five
  have hv := count_mul w hg.1 hg.1 gg
  have nv := aq_live w gg hg.2.1 hg.2.1
  obtain ⟨h,hh,dh⟩ := dj
  have nh : ¬ SameRow Q h o := fun ho =>
    roc_live w (rpow_count pow) ke ((am_zero w dh).mpr (.inr ho))
  have gd : ¬ CountDvd Q e o g d := fixed_small_nonmultiple w hg.1 hg.2.1 hd
    (roc_live w (count_one w) two) ⟨t,rc_succ hd three,roc_live w hd three,an_swap w
      (az_rotate w four two five)⟩
  have vh := op_power_cancel w hg (rpow_succ (rpow_one w (cd_axis w hg.1)) two gg)
    hd hh gd dh vj
  obtain ⟨i,hi,ih⟩ := (rc_cases hh).resolve_left nh
  obtain ⟨x,hx,dg⟩ := cd_mul w hd hg.1
  have xh := am_compose w (aq_comm w dg (cd_axis w hg.1)) dh gj
  obtain ⟨y,_,dv,_⟩ := rpow_total w (cd_axis w hd) hi
  have hm := count_mul w hx hh xh
  have hn := count_mul w hm hm mm
  obtain ⟨u,_,xn⟩ := cd_mul w hx hn
  have uy := op_growth_five_double w two three four five gg dg ih dv xh mm xn
    (divisor_within w hv nh vh)
  obtain ⟨l',_,vv⟩ := cd_mul w hv hv
  obtain ⟨x',_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨r',dd⟩ := (an_group w).reversible.toProbeSum.total l' l'
  obtain ⟨vp,ur⟩ := op_forty w two three four five hp pl pg gg vv pp dd
  obtain ⟨f',q,hf,nf,vf,fy,qa⟩ := op_growth_five_floor w two hp hv nv vv pp dd vp ur
    pow ke ih ((ri_double w two).mp dh) dv
  have vc := (rpow_step w vf ke).mp ((rpow_product w gg trip trip).mpr bb)
  obtain ⟨j',hj',gf⟩ := cd_mul w hg.1 hf
  have gc := op_reassociate w gg gf vc
  obtain ⟨a',_,gn⟩ := cd_mul w hg.1 hn
  have dgn := op_reassociate w dg gn xn
  have jg := op_reassociate w (aq_comm w gc (cd_axis w hj')) gn cn
  obtain ⟨z',_,ju'⟩ := cd_mul w hj' (count_mul w hx hn xn)
  have ju := am_move w ju' am_refl am_refl ((an_group w).single
    (ag_distrib w ((ri_double w two).mp dgn) jg jg ju') rr)
  obtain ⟨b',gq,_⟩ := am_total w (cd_axis w hg.1) q
  have jy := am_compose w gf fy gq
  have gap := op_growth_three_scale w hj' (aq_live w gf hg.2.1 nf) uy ju jy
  have bz := op_within_mul w hg.1 qa gq ga
  have hr := count_mul w (count_mul w hv hf vc) hn cn
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  exact (op_bound w (count_mul w hg.1 ha ga) (count_add w hr hr rr)).resolve_left
    (fun sz => read_no_back w gap (within_trans w bz sz))

#print axioms op_growth_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
