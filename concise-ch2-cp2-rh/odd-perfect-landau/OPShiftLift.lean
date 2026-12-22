import OPShiftPattern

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


/-- Every even positive offset can be retained with an arbitrarily
    late and arbitrarily large prime mark. The cofactor contains the
    whole old norm and agrees on every divisor through the cutoff. -/
theorem op_shift_lift (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (da : CountDvd Q e o d a)
    (aa : am_mul Q e o a a s) (ae : IntrinsicSum Q s e b)
    (hm : rc_count Q e o m)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (dr : CountDvd Q e o d r) :
    ∃ h x u n p q y z, rc_count Q e o h ∧ CountDvd Q e o b h ∧ IntrinsicSum Q a h x ∧
      rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o a x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x u ∧ IntrinsicSum Q u e n ∧ CountPrime Q e o p ∧
      Smaller Q e o x p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
      am_mul Q e o r x y ∧ Smaller Q e o y p ∧ am_mul Q e o r q z ∧
      Within Q e o z x ∧ CountDvd Q e o b q ∧
      ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m →
        CountDvd Q e o i h ∧ (CountDvd Q e o i b ↔ CountDvd Q e o i q) ∧
          (CountDvd Q e o i b ↔ CountDvd Q e o i n) := by
  have hs := count_mul w ha ha aa
  have hb := rc_succ hs ae
  have nb := roc_live w hs ae
  obtain ⟨L,me⟩ := (an_group w).reversible.toProbeSum.total m e
  have hL := rc_succ hm me
  obtain ⟨G,hG,nG,cover⟩ := count_common_multiple w hL
  obtain ⟨B,hB,bb⟩ := cd_mul w hb hb
  obtain ⟨g,hg,bg⟩ := cd_mul w hB hG
  have ng := aq_live w bg (aq_live w bb nb nb) nG
  obtain ⟨F,hF,dg⟩ := cd_mul w (rc_succ (count_one w) two) hg
  obtain ⟨h,x,u,n,p,q,y,z,hh,nh,fh,ah,hx,xx,ue,hp,xp,hq,pq,rx,yp,rq,zx,_⟩ :=
    op_shift_select w two ha na aa ae hg ng dg bb (.inl ⟨G,hG,bg⟩) hr nr dr
  have gh : CountDvd Q e o g h := cd_trans w
    ⟨d,rc_succ (count_one w) two,aq_comm w dg (cd_axis w hg)⟩ fh
  have bh := cd_trans w (show CountDvd Q e o b B from ⟨b,hb,bb⟩)
    (cd_trans w ⟨G,hG,bg⟩ gh)
  have gh' : CountDvd Q e o G h := cd_trans w ⟨B,hB,aq_comm w bg (cd_axis w hG)⟩ gh
  have lh := cd_trans w (cover L hL (roc_live w hm me)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩) gh'
  have mx := (op_bound w hx hm).resolve_left (fun xm =>
    read_no_back w (show Smaller Q e o m L from ⟨e,count_one w,am_one_live w,me⟩)
      (within_trans w (divisor_within w hL nh lh) (within_trans w ⟨a,ha,an_swap w ah⟩ xm)))
  have dh : CountDvd Q e o d h := cd_trans w ⟨g,hg,dg⟩ fh
  have bq := op_shift_retained w ha aa ae nh bh ah xx ue hp xp hq pq
  refine ⟨h,x,u,n,p,q,y,z,hh,bh,ah,hx,cd_add w da dh ah,⟨h,hh,nh,ah⟩,
    mx,xx,ue,hp,xp,hq,pq,rx,yp,rq,zx,bq,?_⟩
  intro i hi ni im
  have ih := cd_trans w (cover i hi ni (within_trans w im ⟨e,count_one w,me⟩)) gh'
  have test := op_shift_pattern w ha aa ae ah xx ue hi ni ih
  have qn : CountDvd Q e o q n := ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
  exact ⟨ih,⟨fun ib => cd_trans w ib bq,fun iq => test.mpr (cd_trans w iq qn)⟩,test⟩

#print axioms op_shift_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
