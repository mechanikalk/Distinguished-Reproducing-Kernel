import OPAheadFar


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


/-- A first return can miss an arbitrarily long initial interval
    yet lie within any prescribed positive fraction of the input.
    The two bounds hold for the same composite norm. -/
theorem op_ahead_delay {R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hb : rc_count Q e o b)
    (hm : rc_count Q e o m) (hR : rc_count Q e o R) :
    ∃ x c n z k u v, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o b x ∧
      am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧ (¬ CountPrime Q e o n) ∧
      OPAheadNext Q e o d x n z ∧ rc_count Q e o k ∧ IntrinsicSum Q x k z ∧
      Smaller Q e o m k ∧ am_mul Q e o R k u ∧ am_mul Q e o d x v ∧ Within Q e o u v := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  obtain ⟨s,hs,mm⟩ := cd_mul w hm hm
  obtain ⟨L,sl⟩ := plus s l
  obtain ⟨x,c,n,p,q,j,_,hx,dx,bx,xx,ce,hp,_,hq,eq,_,pq,rx,jp,_,_,no,limit⟩ :=
    op_ahead_far w two hb (count_add w hs hl sl) hR
  have nx : ¬ SameRow Q x o := fun xo =>
    read_no_back w bx ⟨b,hb,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  obtain ⟨z,next⟩ := op_ahead_next w two hx nx dx xx ce
  obtain ⟨k,hk,nk,xk⟩ := id next.2.2.1
  obtain ⟨u,_,rk⟩ := cd_mul w hR hk
  obtain ⟨v,_,dv⟩ := cd_mul w hd hx
  refine ⟨x,c,n,z,k,u,v,hx,dx,bx,xx,ce,no,next,hk,xk,?_,rk,dv,?_⟩
  · apply (op_bound w hk hm).resolve_left
    intro km
    obtain ⟨i,r,a,zz,ie,ha,an,ar⟩ := id next.2.2.2.1
    obtain ⟨g,_,kk⟩ := cd_mul w hk hk
    obtain ⟨h,gl⟩ := plus g l
    have ah := op_ahead_gap w two three four ha hx next.1 hk nk xk xx ce an zz ie ar kk gl
    exact read_no_back w (limit a ha an) (within_trans w ah
      (op_limit_add w (op_mul_limits w hm hk km km kk mm)
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ gl sl))
  · obtain ⟨i,_,dq⟩ := cd_mul w hd hq
    obtain ⟨y,xi⟩ := plus x i
    exact (op_ahead_upper w two hx nx dx xx ce hp.1 hq eq pq next dq xi hR rx jp xk rk dv).2

#print axioms op_ahead_delay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
