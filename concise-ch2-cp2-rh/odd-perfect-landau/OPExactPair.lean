import OPExactLater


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


theorem op_exact_lower {R : X} (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m)
    (mb : Within Q e o m b) (later : OPExactLater Q e o d R b x n q) :
    OPExactLater Q e o d R m x n q := by
  obtain ⟨hx,dx,bx,hn,nn,no,hq,nq,bq,rest⟩ := later
  exact ⟨hx,dx,op_limit_strict w hm hx mb bx,hn,nn,no,hq,nq,op_limit_strict w hm hq mb bq,rest⟩

/-- Realize any two divisors by two successive later inputs.
    Preserve their common divisor on all four pairs of readings.
    Repeated prime divisors require no coprimality hypothesis. -/
theorem op_exact_pair {R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r)
    (hg : rc_count Q e o g) (gr : CountDvd Q e o g r)
    (hh : rc_count Q e o h) (hr' : CountDvd Q e o h r)
    (hm : rc_count Q e o m)
    (hR : rc_count Q e o R) (nR : ¬ SameRow Q R o) (dR : CountDvd Q e o d R) :
    ∃ x n q z b s, OPExactLater Q e o d R m x n q ∧ OPExactLater Q e o d R m z b s ∧
      Smaller Q e o y x ∧ Smaller Q e o x z ∧ CongruentCount Q e o g x y ∧
      CongruentCount Q e o h z y ∧ CountGCD Q e o r q g ∧ CountGCD Q e o r n g ∧
      CountGCD Q e o r s h ∧ CountGCD Q e o r b h ∧
      ∀ a, CountGCD Q e o g h a → CountGCD Q e o q s a ∧ CountGCD Q e o q b a ∧
        CountGCD Q e o n s a ∧ CountGCD Q e o n b a := by
  have hr := rc_succ (count_mul w hy hy yy) ce
  have nr := roc_live w (count_mul w hy hy yy) ce
  have nh : ¬ SameRow Q h o := by
    obtain ⟨_,_,prod⟩ := hr'
    exact fun ho => nr ((am_zero w prod).mpr (.inl ho))
  obtain ⟨K,mr⟩ := (an_group w).reversible.toProbeSum.total m r
  have mk : Within Q e o m K := ⟨r,hr,mr⟩
  have hk := within_trans w (divisor_within w hh nr hr') ⟨m,hm,an_swap w mr⟩
  obtain ⟨x,n,q,first,yx,xy,rq,rn,read⟩ :=
    op_exact_later w two hy dy yy ce hg gr (count_add w hm hr mr) hR nR dR
  have left := op_exact_lower w hm mk first
  obtain ⟨hx,_,mx,hn,nn,_,hq,nq,_,a,p,_,_,xx,ae,hp,_,pq,_⟩ := id left
  have nx : ¬ SameRow Q x o := fun xo =>
    read_no_back w mx ⟨m,hm,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  have xn := within_trans w (divisor_within w hx (aq_live w xx nx nx) ⟨x,hx,xx⟩)
    (show Within Q e o a n from ⟨e,count_one w,ae⟩)
  have qn := divisor_within w hq nn ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
  obtain ⟨j,hj,_,mj⟩ := mx
  have mn := within_trans w ⟨j,hj,mj⟩ xn
  obtain ⟨z,b,s,second,_,zy,rs,rb,more⟩ :=
    op_exact_later w two hy dy yy ce hh hr' hn hR nR dR
  refine ⟨x,n,q,z,b,s,left,op_exact_lower w hm mn second,yx,
    op_limit_strict w hx second.1 xn second.2.2.1,xy,zy,rq,rn,rs,rb,?_⟩
  intro t gcd
  obtain ⟨hq',hn'⟩ := read h t hh nh hk (op_exact_reverse gcd)
  obtain ⟨qs,qb⟩ := more q t hq nq qn (op_exact_reverse hq')
  exact ⟨qs,qb,more n t hn nn ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    (op_exact_reverse hn')⟩

#print axioms op_exact_lower
#print axioms op_exact_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
