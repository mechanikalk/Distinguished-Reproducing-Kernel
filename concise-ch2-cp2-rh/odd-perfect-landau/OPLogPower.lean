import OPLogFar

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


/-- Remove the scale R from the two comparisons. Raising the common
    bound x ≤ 2^(CR) to q and to x gives x^q ≤ 2^(Cx) and x^x < 2^(Cp)
    on the same squarefree norm, with a single positive coefficient. -/
theorem op_log_power (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    ∃ C, rc_count Q e o C ∧ (¬ SameRow Q C o) ∧ ∀ b, rc_count Q e o b →
    ∃ x a n p q i j u v y z, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountDvd Q e o d x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o p ∧ Smaller Q e o x p ∧
      rc_count Q e o q ∧ am_mul Q e o p q n ∧ OPClean Q e o q ∧ OPClean Q e o n ∧
      (CountPrime Q e o n ↔ SameRow Q q e) ∧
      am_mul Q e o C x i ∧ am_mul Q e o C p j ∧
      rpow_at Q e o x q u ∧ rpow_at Q e o x x v ∧ rpow_at Q e o d i y ∧
      rpow_at Q e o d j z ∧ Within Q e o u y ∧ Smaller Q e o v z := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have big : Smaller Q e o e d := ⟨e,one,am_one_live w,two⟩
  obtain ⟨C,hC,far⟩ := op_log_far w two
  have nC : ¬ SameRow Q C o := by
    intro co
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cr,pw,_,ex,_,xz,_⟩ := far e one
    have ze := (rpow_zero_iff w (cd_axis w hd) ((am_zero w cr).mpr (.inl co))).mp pw
    exact read_no_back w ex (within_trans w xz ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ze⟩)
  refine ⟨C,hC,nC,?_⟩
  intro b hb
  obtain ⟨R,D',Z,x,a,n,p,q,r,s,hR,br,cr,pw,hx,bx,dx,xZ,xx,ae,hp,hq,pq,rx,rp,rq,sx,cq,cn,test⟩ :=
    far b hb
  have nR : ¬ SameRow Q R o := fun ro' =>
    read_no_back w br ⟨b,hb,an_swap w ((rc_add_zero w ro').mpr am_refl)⟩
  have nx : ¬ SameRow Q x o := fun xo =>
    read_no_back w bx ⟨b,hb,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  have xp := op_limit_strict w hx hp.1 (divisor_within w hx (aq_live w rx nR nx)
    ⟨R,hR,aq_comm w rx (cd_axis w hx)⟩) rp
  obtain ⟨i,hi,cx⟩ := cd_mul w hC hx
  obtain ⟨j,hj,cp⟩ := cd_mul w hC hp.1
  obtain ⟨m,_,cs⟩ := cd_mul w hC (count_mul w hR hq rq)
  obtain ⟨l,_,ct⟩ := cd_mul w hC (count_mul w hR hx rx)
  obtain ⟨u,_,xq,_⟩ := rpow_total w (cd_axis w hx) hq
  obtain ⟨v,_,xx',_⟩ := rpow_total w (cd_axis w hx) hx
  obtain ⟨y,_,di,_⟩ := rpow_total w (cd_axis w hd) hi
  obtain ⟨z,_,dj,_⟩ := rpow_total w (cd_axis w hd) hj
  obtain ⟨U,_,zq,_⟩ := rpow_total w (rpow_axis w pw) hq
  obtain ⟨V,_,zx,_⟩ := rpow_total w (rpow_axis w pw) hx
  have dm := op_iterated_power w pw zq (am_compose w cr rq cs)
  have dl := op_iterated_power w pw zx (am_compose w cr rx ct)
  have uy := within_trans w (op_pow_base w hx xq zq xZ)
    (op_delete_pad w hd nd dm (op_within_mul w hC sx cs cx) di)
  have vz := op_limit_strict w (op_period_power_count w hx xx') (op_period_power_count w hd dj)
    (op_pow_base w hx xx' zx xZ) (op_pow_rise w hd big dl dj (op_growth_three_scale w hC nC rp ct cp))
  exact ⟨x,a,n,p,q,i,j,u,v,y,z,hx,bx,dx,xx,ae,hp,xp,hq,pq,cq,cn,test,cx,cp,xq,xx',di,dj,uy,vz⟩

#print axioms op_log_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
