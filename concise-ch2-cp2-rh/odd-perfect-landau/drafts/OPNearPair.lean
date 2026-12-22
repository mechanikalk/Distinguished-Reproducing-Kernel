import OPNearFactors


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


/-- There cannot be a third nonunit factor. The first factor
    bounds p by 3y. A split p=ab would give 3b>y and a>9. -/
theorem op_near_pair {G A : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hy : rc_count Q e o y) (ev : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (next : OPAheadNext Q e o d y n z) (dy : am_mul Q e o d y v)
    (hg : rc_count Q e o g) (tg : am_mul Q e o t g G)
    (tt : am_mul Q e o t t A) (gt : IntrinsicSum Q g A h)
    (ww : am_mul Q e o h h a) (wy : Within Q e o a y)
    (zg : IntrinsicSum Q z G i) (vi : Within Q e o v i)
    (hq : CountPrime Q e o q) (hp : rc_count Q e o p)
    (yp : Smaller Q e o y p) (qp : am_mul Q e o q p n) :
    CountPrime Q e o p := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have nt := roc_live w hd three
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ey⟩ := op_near_margin w two three hy hg tg tt gt ww wy
  have ny : ¬ SameRow Q y o := by
    intro yo
    obtain ⟨j,hj,ej⟩ := ey
    exact am_one_live w (ro_proper w (roc_nonnegative w one) (roc_nonnegative w hj)
      ((ag_rows w am_refl am_refl yo).mp ej)).1
  have ep := op_limit_strict w one hp ey yp
  have eq := (op_bound w hq.1 one).resolve_left fun qe =>
    hq.2.2.1 (count_bound_antisymm w qe (divisor_within w one hq.2.1 ⟨q,hq.1,am_one_left⟩))
  have hit := op_near_factors w two three hy ev yy ce next dy hg tg tt gt ww wy zg vi
  obtain ⟨m,_,tq⟩ := cd_mul w ht hq.1
  obtain ⟨k,hk,ty⟩ := cd_mul w ht hy
  obtain ⟨r,_,qr⟩ := cd_mul w hq.1 hk
  have ym := (hit hq.1 eq ⟨p,hp,qp⟩ tq).1
  have my := am_compose w (aq_comm w tq (cd_axis w hq.1)) ty qr
  have cr := op_growth_three_scale w hy ny ym yy (aq_comm w my (cd_axis w hy))
  have pk := op_limit_cancel w hq.1 hq.2.1 hp hk qp qr (op_many_succ w cr ce)
  refine ⟨hp,op_pow_positive w ep,fun pe => read_no_back w ep
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr pe⟩,?_⟩
  intro B C hB hC bc
  rcases hs_row_cases w B e with be|ne
  · exact .inl be
  rcases hs_row_cases w C e with ce'|ne'
  · exact .inr ce'
  have pn : CountDvd Q e o p n := ⟨q,hq.1,aq_comm w qp (cd_axis w hp)⟩
  have nb : ¬ SameRow Q B o := fun bo => op_pow_positive w ep ((am_zero w bc).mpr (.inl bo))
  have nc : ¬ SameRow Q C o := fun co => op_pow_positive w ep ((am_zero w bc).mpr (.inr co))
  have eb := (op_bound w hB one).resolve_left fun be => ne
    (count_bound_antisymm w be (divisor_within w one nb ⟨B,hB,am_one_left⟩))
  have ec := (op_bound w hC one).resolve_left fun ce' => ne'
    (count_bound_antisymm w ce' (divisor_within w one nc ⟨C,hC,am_one_left⟩))
  obtain ⟨L,_,tb⟩ := cd_mul w ht hB
  obtain ⟨M,_,tc⟩ := cd_mul w ht hC
  have ab := (hit hB eb (cd_trans w ⟨C,hC,bc⟩ pn) tb).2
  have ym'' := (hit hC ec (cd_trans w ⟨B,hB,aq_comm w bc (cd_axis w hC)⟩ pn) tc).1
  obtain ⟨D',_,ac⟩ := cd_mul w (count_mul w ht ht tt) hC
  have kp := op_growth_three_scale w ht nt ym'' ty (op_reassociate w tt tc ac)
  have dp := op_growth_three_scale w hC nc ab (aq_comm w ac (cd_axis w hC)) (aq_comm w bc (cd_axis w hC))
  obtain ⟨i',hi,_,ki⟩ := kp
  exact (read_no_back w dp (within_trans w pk ⟨i',hi,ki⟩)).elim

#print axioms op_near_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
