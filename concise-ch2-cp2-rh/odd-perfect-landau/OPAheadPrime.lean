import OPAheadNext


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


/-- A prime norm can only return by reflection in the norm
    itself. Its first later hit is strictly past the double. -/
theorem op_ahead_prime (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hy : rc_count Q e o y)
    (ny : ¬ SameRow Q y o) (ev : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (dy : am_mul Q e o d y v) (next : OPAheadNext Q e o d y n x)
    (prime : CountPrime Q e o n) :
    Smaller Q e o v x ∧ ∃ i, IntrinsicSum Q n n i ∧ IntrinsicSum Q x y i := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have odd : ¬ CountDvd Q e o d n := fun hit =>
    am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w hy ev yy ce).1 d hd (cd_self w hd) hit))
  have hv := count_mul w hd hy dy
  have yc : Within Q e o y c := divisor_within w hy (aq_live w yy ny ny) ⟨y,hy,yy⟩
  have cn : Smaller Q e o c n := ⟨e,one,am_one_live w,ce⟩
  have yn := op_limit_strict w hy prime.1 yc cn
  obtain ⟨z,a,b,i,hz,_,dz,yz,nn,zy,zz,ae,nb,least⟩ :=
    op_next w two prime odd hy ev yn yy ce (cd_self w prime.1)
  have xz := op_ahead_min w next hz dz yz zz ae prime (cd_self w prime.1) nb
  obtain ⟨A,B,p,xx,be,hp,pn,pb⟩ := id next.2.2.2.1
  have np := (hs_row_cases w n p).resolve_right fun diff => op_distinct_free w prime hp diff pn
  have zx := least x A B next.1 next.2.1 next.2.2.1 xx be (cd_move w pb (am_rev np) am_refl)
  have xy := (ag_rows w (count_bound_antisymm w zx xz) am_refl am_refl).mp zy
  have vc := op_within_mul w hy (divisor_within w hd ny ev) (aq_comm w dy (cd_axis w hy)) yy
  have vn := op_limit_strict w hv prime.1 vc cn
  refine ⟨(op_bound w next.1 hv).resolve_left ?_,i,nn,xy⟩
  intro xv
  have yv : Within Q e o y v := ⟨y,hy,(ri_double w two).mp dy⟩
  obtain ⟨j,_,dv⟩ := cd_mul w hd hv
  exact read_no_back w vn (op_limit_cancel w hd nd prime.1 hv ((ri_double w two).mpr nn) dv
    (op_limit_add w xv yv xy ((ri_double w two).mp dv)))

/-- The first later hit has two disjoint ranges. The composite
    direction constructs a hit before applying minimality. -/
theorem op_ahead_decide (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (ev : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (dy : am_mul Q e o d y v) (next : OPAheadNext Q e o d y n x) :
    (CountPrime Q e o n ↔ Smaller Q e o v x) ∧
      ((¬ CountPrime Q e o n) ↔ Within Q e o x v) := by
  have yes := op_ahead_prime w two hy ny ev yy ce dy next
  have back : (¬ CountPrime Q e o n) → Within Q e o x v := by
    intro no
    obtain ⟨z,b,g,p,hz,dz,yz,zv,zz,be,hp,pn,pg⟩ := op_ahead_witness w two three hy ny ev yy ce dy no
    exact within_trans w (op_ahead_min w next hz dz yz zz be hp pn pg) zv
  refine ⟨⟨fun hp => (yes hp).1,?_⟩,back,fun xv hp => read_no_back w (yes hp).1 xv⟩
  intro vx
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨u,yi⟩ := (an_group w).reversible.toProbeSum.total y i
  rcases op_dichotomy w hi hy ny yy ce yi with prime|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,no⟩
  · exact prime
  exact (read_no_back w vx (back no)).elim

#print axioms op_ahead_prime
#print axioms op_ahead_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
