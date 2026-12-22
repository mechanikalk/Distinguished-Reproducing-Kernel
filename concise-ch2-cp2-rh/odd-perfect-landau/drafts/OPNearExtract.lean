import OPNearThird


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


/-- A late return on a composite norm certifies a prime norm
    on a smaller input. Its prime is the small factor in any split
    with larger cofactor above y. -/
theorem op_near_extract {G A : X} (w : rw_marked Q e o f M D P)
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
    ∃ x b, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Within Q e o x g ∧
      IntrinsicSum Q j x y ∧ am_mul Q e o x x b ∧ IntrinsicSum Q b e q := by
  obtain ⟨⟨x,hx,jx⟩,s,B,_,sg,⟨W,dbl,ws⟩,sj,gg,bs⟩ :=
    op_near_window w two three four hy ev yy ce next dy hg tg tt gt ww wy zg vi hq hp yp qp dq
  have qn : CountDvd Q e o q n := ⟨p,hp,qp⟩
  have xg := op_near_third w two three hy ev yy ce next dy hg tg zg vi hq qn dq hx jx sg sj dbl ws
  obtain ⟨b,_,xx⟩ := cd_mul w hx hx
  obtain ⟨r,be⟩ := (an_group w).reversible.toProbeSum.total b e
  have bj := within_trans w (op_mul_limits w hg hx xg xg xx gg) (within_trans w bs sj)
  obtain ⟨dx,rq⟩ := op_near_parents w two hq hx ev yy ce qn dq jx xx bj be
  exact ⟨x,b,hx,dx,xg,jx,xx,(ag_rows w am_refl am_refl rq).mp be⟩

/-- The prime returned by extraction stays beyond the requested
    input bound when y exceeds twice the norm at that bound plus
    the bound itself. -/
theorem op_near_floor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m)
    (mm : am_mul Q e o m m a) (ae : IntrinsicSum Q a e b)
    (db : am_mul Q e o d b c) (cm : IntrinsicSum Q c m v) (vy : Smaller Q e o v y)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x h) (he : IntrinsicSum Q h e q)
    (dq : am_mul Q e o d q j) (jx : IntrinsicSum Q j x y) : Smaller Q e o m x := by
  apply (op_bound w hx hm).resolve_left
  intro xm
  have qb := (op_shift w (an_swap w he) (an_swap w ae)).mpr (op_mul_limits w hm hx xm xm xx mm)
  exact read_no_back w vy (op_limit_add w (op_within_mul w (rc_succ (count_one w) two) qb dq db)
    xm jx cm)

#print axioms op_near_extract
#print axioms op_near_floor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
