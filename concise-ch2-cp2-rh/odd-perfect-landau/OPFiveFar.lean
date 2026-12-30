import OPFiveGap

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

/-- Reduce the selected root in the even orientation. Bounding the
    earlier norms keeps the reduced input beyond the original bound. -/
theorem op_five_far (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hm : rc_count Q e o m) :
    ∃ y c s p q, rc_count Q e o y ∧ Smaller Q e o m y ∧ CountDvd Q e o d y ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountPrime Q e o p ∧
      Smaller Q e o y p ∧ CongruentCount Q e o g p l ∧ rc_count Q e o q ∧
      am_mul Q e o p q s ∧ Within Q e o q y ∧ (CountPrime Q e o s ↔ SameRow Q q e) := by
  obtain ⟨h,hh,mm⟩ := cd_mul w hm hm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,he⟩ := plus h e
  obtain ⟨u,je⟩ := plus j e
  obtain ⟨p,hp,up,pl,root⟩ := op_five_outside w two three four five (rc_succ (rc_succ hh he) je)
  have odd : ¬ CountDvd Q e o d p := by
    rintro ⟨v,hv,dv⟩
    have pd := count_prime_even w hp two hv (ad_right w (an_group w) two am_one_left am_one_left dv)
    exact read_no_back w up ⟨h,hh,(ag_rows w (am_rev pd) am_refl am_refl).mp
      (an_swap w (az_rotate w he two je))⟩
  obtain ⟨y,c,s,hy,ny,dy,yp,yy,ce,q,hq,pq⟩ := op_even_root w two hp odd root
  have my : Smaller Q e o m y := by
    apply (op_bound w hy hm).resolve_left
    intro ym
    obtain ⟨v,_,mv⟩ := cd_mul w hm hy
    have self : Within Q e o h h := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    have ch := op_target_bound w hy ym yy mv
      (op_target_bound w hm ym (aq_comm w mv (cd_axis w hy)) mm self)
    have sj := (op_shift w (an_swap w ce) (an_swap w he)).mpr ch
    have ps := divisor_within w hp.1 (roc_live w (count_mul w hy hy yy) ce)
      (show CountDvd Q e o p s from ⟨q,hq,pq⟩)
    exact read_no_back w up (within_trans w ps (within_trans w sj ⟨e,count_one w,je⟩))
  obtain ⟨qy,_,_,test⟩ := op_large w hy ny yy ce hp yp hq pq
  exact ⟨y,c,s,p,q,hy,my,dy,yy,ce,hp,yp,pl,hq,pq,qy,test⟩

#print axioms op_five_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
