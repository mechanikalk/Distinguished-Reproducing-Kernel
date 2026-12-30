import OPFiveOutside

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

/-- If the quotient were one, the input square would be congruent to
    three modulo five. Its three possible classes all exclude this. -/
theorem op_five_nonunit (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g) (hy : rc_count Q e o y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s)
    (pl : CongruentCount Q e o g p l) (pq : am_mul Q e o p q s) : ¬ SameRow Q q e := by
  intro qe
  have hg := op_five_prime w two three four five
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have sp := am_congr w pq (am_one_right w (ad_axis w pq)) am_refl qe
  have cp := (ag_rows w am_refl am_refl sp).mp ce
  have ct := op_residue_back w hg.1 hg.2.1 (count_mul w hy hy yy) ht cp four pl
  have tg := az_rotate w four two five
  rcases op_five_square w two three four five hy yy with gc|one'|cl
  · exact fixed_small_nonmultiple w hg.1 hg.2.1 ht (roc_live w hd three)
      ⟨d,hd,roc_live w one two,tg⟩ (residue_dvd_transport w hg.1 ct gc)
  · have et := residue_trans w hg.1 (residue_symm one') ct
    exact fixed_small_nonmultiple w hg.1 hg.2.1 hd (roc_live w one two)
      ⟨t,ht,roc_live w hd three,an_swap w tg⟩ (residue_gap_dvd w hg.1 hd (an_swap w three) et)
  obtain ⟨j,hj,gj⟩ := residue_gap_dvd w hg.1 one four (residue_trans w hg.1 (residue_symm ct) cl)
  exact hg.2.2.1 (factor_one w hg.1 hj gj).1

/-- For a factor in the fourth class modulo five, neither the unit
    quotient nor the residual gap two survives the square tests. -/
theorem op_five_gap (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g) (ten : IntrinsicSum Q g g i)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s)
    (hp : CountPrime Q e o p) (yp : Smaller Q e o y p)
    (pl : CongruentCount Q e o g p l) (hq : rc_count Q e o q)
    (pq : am_mul Q e o p q s) (qy : Within Q e o q y) :
    (¬ SameRow Q q e) ∧ ∃ h r k a b u v,
      rc_count Q e o h ∧ rc_count Q e o r ∧ rc_count Q e o k ∧
      IntrinsicSum Q q h y ∧ IntrinsicSum Q y r p ∧ IntrinsicSum Q h k r ∧
      am_mul Q e o h h a ∧ IntrinsicSum Q a e u ∧ am_mul Q e o q k u ∧
      am_mul Q e o r r b ∧ IntrinsicSum Q b e v ∧ am_mul Q e o p k v ∧
      CountDvd Q e o d k ∧ Within Q e o i k := by
  obtain ⟨h,r,k,a,b,u,v,hh,hr,hk,qh,yr,kr,h2,ae,qk,r2,be,pk⟩ :=
    op_mirror_pair w hy hp.1 hq yy ce pq yp qy
  obtain ⟨_,_,_,_,dk⟩ := op_mirror_pair_parity w two hy dy hp.1 hq yy ce pq hh hk qh yr h2 ae qk
  refine ⟨op_five_nonunit w two three four five hy yy ce pl pq,
    h,r,k,a,b,u,v,hh,hr,hk,qh,yr,kr,h2,ae,qk,r2,be,pk,dk,?_⟩
  apply (op_mirror_pair_gap w two three four five ten hh h2 ae dk
    ⟨q,hq,aq_comm w qk (cd_axis w hk)⟩).resolve_left
  intro kd
  have unit := am_one_right w (cd_axis w hp.1)
  have pp := ag_distrib w two unit unit (am_move w pk am_refl kd am_refl)
  exact op_five_no_square w two three four five pl hr r2 be pp

#print axioms op_five_nonunit
#print axioms op_five_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
