import OPNearProduct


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


/-- A late first hit forces every split with p above y to
    put twice the small prime between y−3g and y. -/
theorem op_near_window {G A : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hy : rc_count Q e o y) (ev : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (next : OPAheadNext Q e o d y n z) (dy : am_mul Q e o d y v)
    (hg : rc_count Q e o g) (tg : am_mul Q e o t g G)
    (tt : am_mul Q e o t t A) (gt : IntrinsicSum Q g A h)
    (ww : am_mul Q e o h h a) (wy : Within Q e o a y)
    (zg : IntrinsicSum Q z G i) (vi : Within Q e o v i)
    (hq : CountPrime Q e o q) (hp : rc_count Q e o p)
    (yp : Smaller Q e o y p) (qp : am_mul Q e o q p n) (dq : am_mul Q e o d q j) :
    Within Q e o j y ∧ ∃ s b, rc_count Q e o s ∧ IntrinsicSum Q s G y ∧
      (∃ W, IntrinsicSum Q G G W ∧ Smaller Q e o W s) ∧ Within Q e o s j ∧ am_mul Q e o g g b ∧ Within Q e o b s := by
  obtain ⟨s,b,H,J,T,hs,sg,gg,bs,tH,hh,ja,ty,gs,ey⟩ :=
    op_near_margin w two three hy hg tg tt gt ww wy
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have hj := count_mul w hd hq.1 dq
  have yv := (ri_double w two).mp dy
  obtain ⟨m,ys⟩ := plus y s
  have mz := (op_shift w (an_swap w (bezout_translate w sg ys yv)) (an_swap w zg)).mp vi
  obtain ⟨u,yj⟩ := plus y j
  have eq := (op_bound w hq.1 one).resolve_left fun qe =>
    hq.2.2.1 (count_bound_antisymm w qe (divisor_within w one hq.2.1 ⟨q,hq.1,am_one_left⟩))
  have zu := op_ahead_translate w two hy ev yy ce hq.1 eq ⟨p,hp,qp⟩ next dq yj
  refine ⟨(op_bound w hj hy).resolve_right ?_,s,b,hs,sg,gs,(op_shift w ys yj).mp
    (within_trans w mz zu),gg,bs⟩
  intro high
  obtain ⟨B,vs⟩ := plus v s
  obtain ⟨r,yz⟩ := plus y z
  have hB := count_add w (count_mul w hd hy dy) hs vs
  have hr := count_add w hy next.1 yz
  have br := (op_shift w (az_rotate w yv ys vs) yz).mpr mz
  obtain ⟨E,hE,dl⟩ := cd_mul w hd (rc_succ (rc_succ hd three) four)
  obtain ⟨U,_,en⟩ := cd_mul w hE (rc_succ (count_mul w hy hy yy) ce)
  obtain ⟨V,_,bb⟩ := cd_mul w hB hB
  obtain ⟨L,_,rr⟩ := cd_mul w hr hr
  have low := op_near_square w two three four hy hs (count_mul w (rc_succ hd three) hg tg) sg dy vs yy ce dl en bb ey tH hh tt ja ty
  have up := op_near_product w two three four hy ey ev yy ce next yz hq hp yp qp dq high dl en rr
  exact read_no_back w low (within_trans w (op_mul_limits w hr hB br br bb rr) up)

#print axioms op_near_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
