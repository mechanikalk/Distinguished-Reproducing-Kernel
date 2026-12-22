import OPLogMark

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


/-- The two requirements on the side of a square scan in the
    factorial comparison. The grid constant is independent of R. -/
def OPLogSide (Q : X → X → Prop) (e o d t l i F R n : X) : Prop :=
  ∃ g m a r Y G H Z, rc_count Q e o g ∧ OPGridScale Q e o d t l g ∧
    am_mul Q e o R F m ∧ am_mul Q e o m i a ∧ am_mul Q e o l a r ∧
    rpow_at Q e o d r Y ∧ rpow_at Q e o Y t G ∧ rpow_at Q e o G t H ∧
    am_mul Q e o H g Z ∧ Within Q e o a n ∧ Smaller Q e o Z n

/-- One coefficient works at every positive R. The first part of
    the exponent pays for the two cubes. The rest exceeds the grid
    constant and covers the linear side requirement. -/
theorem op_log_side {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (eight : am_mul Q e o l d i) (hF : rc_count Q e o F) :
    ∃ A, rc_count Q e o A ∧ ∀ R s y n, rc_count Q e o R → (¬ SameRow Q R o) →
      am_mul Q e o A R s → rpow_at Q e o d s y → am_mul Q e o R y n →
      OPLogSide Q e o d t l i F R n := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hi := count_mul w hl hd eight
  have big : Smaller Q e o e d := ⟨e,one,am_one_live w,two⟩
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,hg,_,grid⟩ := op_grid_scale w two three four
  obtain ⟨a,ha,ia⟩ := cd_mul w hi hF
  obtain ⟨b,hb,lb⟩ := cd_mul w hl ha
  obtain ⟨c,hc,tc⟩ := cd_mul w ht hb
  obtain ⟨j,hj,tj⟩ := cd_mul w ht hc
  obtain ⟨x,ge⟩ := plus g e
  obtain ⟨k,ax⟩ := plus a x
  obtain ⟨A,jk⟩ := plus j k
  have hx := rc_succ hg ge
  have hk := count_add w ha hx ax
  have nk : ¬ SameRow Q k o := fun ko => roc_live w hg ge (ro_proper w
    (roc_nonnegative w ha) (roc_nonnegative w hx) ((ag_rows w am_refl am_refl ko).mp ax)).2
  refine ⟨A,count_add w hj hk jk,?_⟩
  intro R s y n hR nR ar dy ry
  obtain ⟨m,hm,fr⟩ := cd_mul w hF hR
  obtain ⟨u,_,au⟩ := cd_mul w ha hR
  obtain ⟨r,hr,br⟩ := cd_mul w hb hR
  obtain ⟨v,hv,cv⟩ := cd_mul w hc hR
  obtain ⟨p,_,jp⟩ := cd_mul w hj hR
  obtain ⟨q,hq,kq⟩ := cd_mul w hk hR
  have lr := op_reassociate w lb au br
  obtain ⟨Y,_,dr,_⟩ := rpow_total w (cd_axis w hd) hr
  obtain ⟨G,_,yt,_⟩ := rpow_total w (rpow_axis w dr) ht
  obtain ⟨H,_,gt,_⟩ := rpow_total w (rpow_axis w yt) ht
  have dv := op_iterated_power w dr yt (aq_comm w (op_reassociate w tc br cv) (cd_axis w hr))
  have dp := op_iterated_power w dv gt (aq_comm w (op_reassociate w tj cv jp) (cd_axis w hv))
  have hH := op_period_power_count w hd dp
  obtain ⟨Z,hZ,hg'⟩ := cd_mul w hH hg
  obtain ⟨B,_,dq,_⟩ := rpow_total w (cd_axis w hd) hq
  have hB := op_period_power_count w hd dq
  have hy := op_period_power_count w hd dy
  have by' := (rpow_add_iff w dp dq (ad_right w (an_group w) jk jp kq ar)).mp dy
  have qB := op_pow_covers w hd big dq
  have uq := op_within_mul w hR (show Within Q e o a k from ⟨x,hx,ax⟩)
    (aq_comm w au (cd_axis w hR)) (aq_comm w kq (cd_axis w hR))
  have xq := within_trans w (show Within Q e o x k from ⟨a,ha,an_swap w ax⟩)
    (divisor_within w hk (aq_live w kq nk nR) ⟨R,hR,kq⟩)
  have gB := (op_bound w hB hg).resolve_left fun bg =>
    read_no_back w ⟨e,one,am_one_live w,ge⟩ (within_trans w xq (within_trans w qB bg))
  have yn := divisor_within w hy (aq_live w ry nR (op_pow_live w nd dy))
    ⟨R,hR,aq_comm w ry (cd_axis w hy)⟩
  have By := divisor_within w hB (op_pow_live w nd dy) ⟨H,hH,aq_comm w by' (cd_axis w hB)⟩
  exact ⟨g,m,u,r,Y,G,H,Z,hg,grid,aq_comm w fr (cd_axis w hR),
    aq_comm w (op_reassociate w ia fr au) (cd_axis w hm),lr,dr,yt,gt,hg',
    within_trans w uq (within_trans w qB (within_trans w By yn)),
    (op_bound w (count_mul w hR hy ry) hZ).resolve_left fun nz =>
      read_no_back w (op_growth_three_scale w hH (op_pow_live w nd dp) gB hg' by')
        (within_trans w yn nz)⟩

#print axioms OPLogSide
#print axioms op_log_side
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
