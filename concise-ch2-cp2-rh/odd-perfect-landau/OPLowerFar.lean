import OPLowerTest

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

/-- Both directions include the change in the bound. -/
theorem op_lower_far (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    (∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
    (∀ m, rc_count Q e o m → ∃ p g q y c s j, CountPrime Q e o p ∧ Smaller Q e o m p ∧
      (¬ CountDvd Q e o d p) ∧ TurnRoot Q e o p ∧ IntrinsicSum Q p d g ∧ am_mul Q e o p p q ∧
      rc_count Q e o y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s ∧
      IntrinsicSum Q y y j ∧ Smaller Q e o j q ∧ CountDvd Q e o g y) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  constructor
  · intro many m hm
    obtain ⟨l,me⟩ := plus m e
    obtain ⟨x,a,p,hx,lx,xx,ae,hp⟩ := many l (rc_succ hm me)
    have mx := (op_bound w hx hm).resolve_left
      (fun xm => read_no_back w lx (within_trans w xm ⟨e,count_one w,me⟩))
    have nx : ¬ SameRow Q x o := by
      rintro xo
      obtain ⟨k,hk,nk,mk⟩ := id mx
      exact nk (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hk)
        ((ag_rows w am_refl am_refl xo).mp mk)).2
    have dx := (cd_decide w hd hx).resolve_right
      (fun ox => read_no_back w lx ⟨m,hm,(ag_rows w
        (am_rev ((op_square_odd w two hx ox xx ae).2.mp hp)) am_refl am_refl).mp (an_swap w me)⟩)
    have odd : ¬ CountDvd Q e o d p := by
      intro dp
      obtain ⟨v,hv,dv⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩) dp ae
      exact am_one_live w (rc_injective w two
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hv dv).1)
    have mp := (op_bound w hp.1 hm).resolve_left (fun pm => read_no_back w mx
      (within_trans w (count_square_bound w hx xx) (within_trans w ⟨e,count_one w,ae⟩ pm)))
    have root : TurnRoot Q e o p := ⟨x,a,p,hx,xx,ae,cd_self w hp.1⟩
    obtain ⟨g,pd⟩ := plus p d
    obtain ⟨q,_,pp⟩ := cd_mul w hp.1 hp.1
    obtain ⟨y,c,s,j,hy,_,yy,ce,qs,dy,jq,_,test⟩ := op_lower_test w two hp odd root pd pp
    exact ⟨p,g,q,y,c,s,j,hp,mp,odd,root,pd,pp,hy,yy,ce,qs,dy,jq,test.mpr ⟨x,a,hx,nx,dx,xx,ae⟩⟩
  intro many m hm
  obtain ⟨t,ht,mm⟩ := cd_mul w hm hm
  obtain ⟨l,te⟩ := plus t e
  obtain ⟨p,g,q,y,c,s,j,hp,lp,odd,root,pd,pp,hy,yy,ce,qs,dy,jq,gy⟩ :=
    many l (rc_succ ht te)
  obtain ⟨z,_,_,_,_,_,_,_,_,_,_,only,test⟩ := op_lower_test w two hp odd root pd pp
  obtain ⟨x,a,hx,_,_,xx,ae⟩ := test.mp (cd_move w gy am_refl (only y c s j hy yy ce qs dy jq))
  refine ⟨x,a,p,hx,?_,xx,ae,hp⟩
  apply (op_bound w hx hm).resolve_left
  intro xm
  obtain ⟨v,_,mv⟩ := cd_mul w hm hx
  have self : Within Q e o t t := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have at' := op_target_bound w hx xm xx mv
    (op_target_bound w hm xm (aq_comm w mv (cd_axis w hx)) mm self)
  exact read_no_back w lp ((op_shift w (an_swap w ae) (an_swap w te)).mpr at')

#print axioms op_lower_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
