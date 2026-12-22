import OPNearSquare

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


/-- A defect of up to G=3g is allowed. The square of g+9
    leaves room for g² and for twice 3G plus nine. -/
theorem op_near_margin {G A : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hy : rc_count Q e o y) (hg : rc_count Q e o g)
    (tg : am_mul Q e o t g G) (tt : am_mul Q e o t t A)
    (gt : IntrinsicSum Q g A h) (ww : am_mul Q e o h h a) (wy : Within Q e o a y) :
    ∃ s b H J T, rc_count Q e o s ∧ IntrinsicSum Q s G y ∧
      am_mul Q e o g g b ∧ Within Q e o b s ∧ am_mul Q e o t G H ∧
      IntrinsicSum Q H H J ∧ IntrinsicSum Q J A T ∧
      Within Q e o T y ∧ (∃ W, IntrinsicSum Q G G W ∧ Smaller Q e o W s) ∧ Within Q e o e y := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have nt := roc_live w hd three
  have hA := count_mul w ht ht tt
  have hG := count_mul w ht hg tg
  have hh := count_add w hg hA gt
  obtain ⟨b,hb,gg⟩ := cd_mul w hg hg
  obtain ⟨H,hH,th⟩ := cd_mul w ht hG
  have ag := am_compose w tt tg th
  obtain ⟨J,dbl⟩ := plus H H
  obtain ⟨B,_,aa⟩ := cd_mul w hA hA
  obtain ⟨T,ja⟩ := plus J A
  obtain ⟨K,jb⟩ := plus J B
  obtain ⟨u,_,gh⟩ := cd_mul w hg hh
  obtain ⟨v,_,ah⟩ := cd_mul w hA hh
  have bh := ag_distrib w gt gg (aq_comm w ag (cd_axis w hg)) gh
  have ha := ag_distrib w gt ag aa ah
  have uv := ad_right w law gt gh ah ww
  have bk := az_rotate w bh (az_rotate w dbl ha jb) uv
  have ab := op_isolate_gap w hA (aq_live w tt nt nt) hA aa
  obtain ⟨R,bt⟩ := plus b T
  have ry := within_trans w ((op_shift w bt bk).mpr ((op_shift w ja jb).mpr ab)) wy
  have ty := within_trans w ⟨b,hb,an_swap w bt⟩ ry
  have gh' := op_isolate_gap w ht nt hG th
  have gT := within_trans w (within_trans w gh' ⟨H,hH,dbl⟩) ⟨A,hA,ja⟩
  obtain ⟨s,hs,gs⟩ := within_trans w gT ty
  obtain ⟨i,bg⟩ := plus b G
  have bs := (op_shift w (an_swap w bg) gs).mp
    (within_trans w ((op_shift w bg bt).mpr gT) ry)
  obtain ⟨j,dg⟩ := plus G G
  have jg := ad_right w law three ((ri_double w two).mpr dg) am_one_left th
  have js := (op_bound w hs (count_add w hG hG dg)).resolve_left fun sj =>
    read_no_back w ⟨A,hA,aq_live w tt nt nt,ja⟩ (within_trans w ty
      (within_trans w ((op_shift w gs (an_swap w jg)).mpr sj) ⟨H,hH,dbl⟩))
  have ea := within_trans w ⟨d,hd,an_swap w three⟩ (op_isolate_gap w ht nt ht tt)
  have ey := within_trans w ea (within_trans w ⟨J,count_add w hH hH dbl,an_swap w ja⟩ ty)
  exact ⟨s,b,H,J,T,hs,an_swap w gs,gg,bs,th,dbl,ja,ty,⟨j,dg,js⟩,ey⟩

#print axioms op_near_margin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
