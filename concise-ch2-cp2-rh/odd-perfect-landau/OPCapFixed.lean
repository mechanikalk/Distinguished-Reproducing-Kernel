import OPCapLong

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


/-- A cap applies to every full power with this multiplier.
    The comparison reads the multiplier from the complement. -/
def OPCapAt (Q : X → X → Prop) (e o d v Z : X) : Prop :=
  ∀ n c s p k a m j u, DivisorRead Q e o n c s → (¬ CountDvd Q e o d n) →
    IntrinsicSum Q n n s → CountPrime Q e o p → rpow_at Q e o p k a →
    (¬ SameRow Q k o) → am_mul Q e o a m n → (¬ CountDvd Q e o p m) →
    DivisorRead Q e o m j u → am_mul Q e o v a u → Within Q e o a Z

/-- The base p and exponent k are both free after the cap has
    been chosen. Use the pure reading when it carries half of k.
    Otherwise the same mixed source supplies a bounded quotient. -/
theorem op_cap_fixed (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o) :
    ∃ Z, rc_count Q e o Z ∧ OPCapAt Q e o d v Z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨T,tt⟩ := plus v v
  obtain ⟨R,hR,short⟩ := op_cap_short w two hv nv
  obtain ⟨S,hS,long⟩ := op_cap_long w two hv nv (count_add w hv hv tt)
  obtain ⟨Z,rs⟩ := plus R S
  refine ⟨Z,count_add w hR hS rs,?_⟩
  intro n c s p k a m j u read odd perfect hp pow nk am free base va
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨h,b,first,_⟩ := divisor_read_exists w ha na
  obtain ⟨L,ke⟩ := plus k e
  obtain ⟨v',z,r,y,hv',_,_,pv',va',mm,vb',vl',rr,_,pick⟩ :=
    op_share_limit w two read odd perfect hp pow nk first base am free ke
  have eq := (am_cancel w na (aq_comm w va' (cd_axis w ha)) (aq_comm w va (cd_axis w ha))).mpr am_refl
  have pv : ¬ CountDvd Q e o p v := fun hit => pv' (cd_move w hit am_refl (am_rev eq))
  have hd := rc_succ (count_one w) two
  obtain ⟨V,_,dv,_⟩ := rpow_total w (cd_axis w hd) hv
  have low := op_pow_covers w hd ⟨e,count_one w,am_one_live w,two⟩ dv
  obtain ⟨C,h',U,i,x,g,l,D',_,scan,_,pi,cy,cc,uc,hx,source,vx,ig,kl⟩ :=
    pick v V dv (within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩ low)
  obtain ⟨t,ii⟩ := plus i i
  have hi := rpow_count pi
  rcases op_bound w (rpow_count pow) (count_add w hi hi ii) with kt|tk
  · have nr := aq_live w vl' (fun vo => nv (am_trans (am_rev eq) vo)) (roc_live w (rpow_count pow) ke)
    have bound := divisor_within w (count_read_counts w scan.2).1 (aq_live w rr nr nr) cy
    obtain ⟨Y,yy⟩ := plus y y
    have uy := within_trans w uc (op_limit_add w bound bound cc yy)
    exact within_trans w (short p k i L a U r y Y hp pow pi ke ⟨t,ii,kt⟩
      (am_move w vl' eq am_refl am_refl) rr yy uy) ⟨S,hS,rs⟩
  have src : OPShareSource Q e o p m v x := by
    obtain ⟨q,a',Y,h'',W,g',B,hq,tq,nj,full,power,hg,ng,ge,gv,px,gx⟩ := source
    exact ⟨q,a',Y,h'',W,g',B,hq,tq,nj,full,power,hg,ng,ge,cd_move w gv am_refl eq,px,gx⟩
  obtain ⟨u',c',r',n',hu,nu,hc,hr,nr,ux,lc,cr,ut⟩ :=
    op_cap_length w pow ke hi hv hx vx ig kl ii tt (op_cap_source w hp pow pv base va src) tk
  exact within_trans w (long p k L a h b m z x u' c' r' n' hp pow ke first pv mm
    (am_move w vb' eq am_refl am_refl) src hu nu nr hr hc ux lc cr ut) ⟨R,hR,an_swap w rs⟩

#print axioms OPCapAt
#print axioms op_cap_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
