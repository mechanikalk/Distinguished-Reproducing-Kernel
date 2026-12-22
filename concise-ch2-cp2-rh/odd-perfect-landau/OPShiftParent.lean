import OPShiftEdge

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


/-- Prescribe the first shared input of a later marked input.
    Its new prime can exceed any specified even multiple of the input. -/
theorem op_shift_parent {R : X} (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r)
    (hp : CountPrime Q e o p) (yp : Smaller Q e o y p)
    (pr : CountDvd Q e o p r) (hm : rc_count Q e o m)
    (hR : rc_count Q e o R) (nR : ¬ SameRow Q R o) (dR : CountDvd Q e o d R) :
    ∃ x a b l q v z, OPShiftEdge Q e o d y x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
      CountPrime Q e o l ∧ Smaller Q e o x l ∧ rc_count Q e o q ∧ am_mul Q e o l q b ∧
      am_mul Q e o R x v ∧ Smaller Q e o v l ∧ am_mul Q e o R q z ∧ Within Q e o z x ∧
      CountDvd Q e o p q ∧ CountGCD Q e o b r p ∧
      (∀ i, CountPrime Q e o i → Within Q e o i m → CountDvd Q e o i q → SameRow Q i p) ∧
      ∀ i, CountPrime Q e o i → CountDvd Q e o i q → Within Q e o p i := by
  have hr := rc_succ (count_mul w hy hy yy) ce
  obtain ⟨j,mr⟩ := (an_group w).reversible.toProbeSum.total m r
  have mj : Within Q e o m j := ⟨r,hr,mr⟩
  have rj : Within Q e o r j := ⟨m,hm,an_swap w mr⟩
  have hj := count_add w hm hr mr
  obtain ⟨A,S,B,hA,dA,ja,ya,sq,plus,_,_,pB,only,first,_⟩ :=
    op_prescribe w two hy dy yy ce hp yp pr hj
  have nA : ¬ SameRow Q A o := by
    intro ao
    exact read_no_back w ja ⟨j,hj,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩
  obtain ⟨h,x,a,b,l,q,v,z,_,_,_,hx,dx,ax,jx,xx,ae,hl,xl,hq,lq,rx,vl,rq,zx,bq,tests⟩ :=
    op_shift_lift w two hA nA dA sq plus hj hR nR dR
  have hb := rc_succ (count_mul w hx hx xx) ae
  have pq := cd_trans w pB bq
  have pb := cd_trans w pq ⟨l,hl.1,aq_comm w lq (cd_axis w hq)⟩
  obtain ⟨s,hs,_,ys⟩ := ya
  have yx := op_limit_strict w hy hx ⟨s,hs,ys⟩ ax
  have keep : ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o t y →
      am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v := by
    intro t u v ht dt ty tt ue i hi ib iv
    have nv := roc_live w (count_mul w ht ht tt) ue
    have ni : ¬ SameRow Q i o := by
      obtain ⟨_,_,prod⟩ := iv
      exact fun io => nv ((am_zero w prod).mpr (.inl io))
    obtain ⟨k,hk,_,tk⟩ := id ty
    have le : Within Q e o t y := ⟨k,hk,tk⟩
    have uc := op_mul_limits w hy ht le le tt yy
    have vr := (op_shift w (an_swap w ue) (an_swap w ce)).mpr uc
    have ij := within_trans w (divisor_within w hi nv iv) (within_trans w vr rj)
    exact first t u v ht dt ty tt ue i hi ((tests i hi ni ij).2.2.mpr ib) iv
  have node : OPShiftNode Q e o d x := ⟨hx,dx,a,b,l,xx,ae,hl,xl,q,hq,lq⟩
  have all : ∀ i, CountPrime Q e o i → Within Q e o i j →
      CountDvd Q e o i q → SameRow Q i p :=
    fun i hi ij iq => only i hi ij ((tests i hi.1 hi.2.1 ij).2.1.mpr iq)
  refine ⟨x,a,b,l,q,v,z,⟨hy,dy,yx,node,c,r,a,b,p,yy,ce,xx,ae,hp,pr,pb,keep⟩,
    op_limit_strict w hm hx mj jx,xx,ae,hl,xl,hq,lq,rx,vl,rq,zx,pq,
    (op_first_gcd w two hb hy dy yy ce hp pb pr keep).2.2.1,
    fun i hi im => all i hi (within_trans w im mj),?_⟩
  intro i hi iq
  apply (op_bound w hp.1 hi.1).resolve_right
  intro ip
  obtain ⟨k,hk,_,ik⟩ := id ip
  have pj := within_trans w (divisor_within w hp.1 (roc_live w (count_mul w hy hy yy) ce) pr) rj
  have eq := all i hi (within_trans w ⟨k,hk,ik⟩ pj) iq
  exact read_no_back w ip ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩

#print axioms op_shift_parent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
