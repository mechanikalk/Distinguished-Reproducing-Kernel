import OPClassElevenHalf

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

/-- The two complementary readings exclude the multiplier 22. -/
theorem op_class_eleven_miss {F S I E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (seven : IntrinsicSum Q t l S) (eleven : IntrinsicSum Q S l I)
    (double : am_mul Q e o d I E)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (ea : am_mul Q e o E a u) : False := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have pd : CountPrime Q e o d :=
    ⟨hd,nd,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hx hy => factor_two w hx hy two⟩
  obtain ⟨X',_,tl⟩ := cd_mul w ht (rc_succ ht four)
  obtain ⟨hi,ie⟩ := op_class_eleven_prime w two three four five seven eleven tl
  have hm := (count_read_counts w base.2).1
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have oa : ¬ CountDvd Q e o d a := fun da => odd (cd_trans w da ⟨m,hm,am⟩)
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  have op' : ¬ CountDvd Q e o d p := fun dp => oa (cd_trans w dp pa)
  obtain ⟨h,b,first,_,hb,_⟩ := divisor_read_exists w ha na
  have bu := (op_chain_product w hp pow free am first base read).2
  obtain ⟨x,hx,bi⟩ := cd_mul w hb hi.1
  obtain ⟨z,_,be⟩ := cd_mul w hb (count_mul w hd hi.1 double)
  have za := am_compose w be ea bu
  obtain ⟨v,_,xa⟩ := cd_mul w hx ha
  have xx := ag_distrib w ((ri_double w two).mp double) bi bi be
  have vn := ri_half_unique w (ad_right w (an_group w) xx xa xa za) perfect am_refl
  have xm := (am_cancel w na (aq_comm w xa (cd_axis w ha)) am).mpr vn
  have ib := am_move w (aq_comm w bi (cd_axis w hi.1)) am_refl am_refl xm
  have im : CountDvd Q e o I m := ⟨b,hb,ib⟩
  have oi : ¬ CountDvd Q e o d I := fun di => om (cd_trans w di im)
  have pi : ¬ CountDvd Q e o p I := fun hit => free (cd_trans w hit im)
  have pD := op_distinct_free w pd hp (fun dp => op' (cd_move w (cd_self w hd) am_refl dp))
  have pe : ¬ CountDvd Q e o p E := fun hit => pi ((count_euclid w hp hd hi.1 double hit).resolve_left pD)
  obtain ⟨N,hN,ia⟩ := cd_mul w hi.1 ha
  have dn := op_reassociate w double ia ea
  have on' : ¬ CountDvd Q e o d N := fun hit => oa ((count_euclid w pd hi.1 ha ia hit).resolve_left oi)
  have once : ¬ CountDvd Q e o l u := fun lu => on' (op_unscale w nd hd (op_four w two three four) dn lu)
  obtain ⟨q,i,Y,r,y,h',g,c',v',b',hq,_,oj,ql,_,_,qy,yr,miss,hy,yy,scan,rest,hb',db,_⟩ :=
    op_shape w two three four base om ⟨N,hN,dn⟩ once
  obtain ⟨hr,_,hv⟩ := count_read_counts w rest.2
  have hY := op_period_power_count w hq.1 qy
  have or' : ¬ CountDvd Q e o d r := fun dr => om (cd_trans w dr ⟨Y,hY,aq_comm w yr (cd_axis w hr)⟩)
  have ov := (op_square_read w two rest or').mpr ⟨y,hy,yy⟩
  have gv := (op_chain_product w hq qy miss yr scan rest base).2
  obtain ⟨n',_,bv⟩ := cd_mul w hb' hv
  have eq := (am_cancel w nd (op_reassociate w db bv gv) dn).mpr am_refl
  have vn' : CountDvd Q e o v' N := ⟨b',hb',am_move w (aq_comm w bv (cd_axis w hv)) am_refl am_refl eq⟩
  have qi := op_class_eleven_distinct w two three four seven eleven hq ql
  have back := op_class_eleven_back w two three four five tl hi ⟨e,one,ie⟩ pd hp pi pow first ia ib
    rest or' ov vn' hq qi qy yr
  exact op_class_eleven_half w two three four seven eleven double hi pd hp op' pow pe ea
    hq ql oj qy scan ⟨v',hv,gv⟩ back

#print axioms op_class_eleven_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
