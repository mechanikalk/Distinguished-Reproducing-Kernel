import OPNearExtract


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


/-- No nonunit divisor can have its triple at or below y.
    Translation bounds the first return even for a composite divisor. -/
theorem op_near_factors {G A : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hy : rc_count Q e o y) (ev : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (next : OPAheadNext Q e o d y n z) (dy : am_mul Q e o d y v)
    (hg : rc_count Q e o g) (tg : am_mul Q e o t g G)
    (tt : am_mul Q e o t t A) (gt : IntrinsicSum Q g A h)
    (ww : am_mul Q e o h h a) (wy : Within Q e o a y)
    (zg : IntrinsicSum Q z G i) (vi : Within Q e o v i)
    (hm : rc_count Q e o m) (em : Smaller Q e o e m)
    (mn : CountDvd Q e o m n) (tm : am_mul Q e o t m r) :
    Smaller Q e o y r ∧ Smaller Q e o A m := by
  obtain ⟨s,_,_,_,_,hs,sg,_,_,_,_,_,_,⟨W,dbl,ws⟩,_⟩ :=
    op_near_margin w two three hy hg tg tt gt ww wy
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hG := count_mul w ht hg tg
  have hr := count_mul w ht hm tm
  have hA := count_mul w ht ht tt
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,_,dm⟩ := cd_mul w hd hm
  obtain ⟨u,yj⟩ := plus y j
  obtain ⟨k,ys⟩ := plus y s
  have kv := bezout_translate w sg ys ((ri_double w two).mp dy)
  have kz := (op_shift w (an_swap w kv) (an_swap w zg)).mp vi
  have zu := op_ahead_translate w two hy ev yy ce hm em mn next dm yj
  have sj := (op_shift w ys yj).mp (within_trans w kz zu)
  have gm := (op_bound w hm hG).resolve_left fun mg =>
    read_no_back w ws (within_trans w sj (op_within_mul w hd mg dm ((ri_double w two).mpr dbl)))
  have jm := ad_right w (an_group w) three dm am_one_left tm
  obtain ⟨B,jg⟩ := plus j G
  have yr := (op_bound w hr hy).resolve_left fun ry => read_no_back w gm
    ((op_shift w jm jg).mp (within_trans w ry
      ((op_shift w (an_swap w sg) (an_swap w jg)).mpr sj)))
  have ah : Within Q e o A h := ⟨g,hg,an_swap w gt⟩
  have th := within_trans w (op_isolate_gap w ht (roc_live w hd three) ht tt) ah
  exact ⟨yr,(op_bound w hm hA).resolve_left fun ma =>
    read_no_back w yr (within_trans w (op_mul_limits w (count_add w hg hA gt) hm th
      (within_trans w ma ah) tm ww) wy)⟩

#print axioms op_near_factors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
