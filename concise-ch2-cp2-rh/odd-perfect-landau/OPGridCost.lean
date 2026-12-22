import OPGridPartition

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
variable {W G E F P' T D' X' Y U V R S L : X}

/-- With j = 3b and i = 2(4b), the cube of b^j contains
    exactly the two powers at lengths i and b. -/
theorem op_grid_cost_split (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (lk : am_mul Q e o l b k) (tj : am_mul Q e o t b j)
    (dk : am_mul Q e o d k i) (powZ : rpow_at Q e o b j z) (cubeZ : rpow_at Q e o z t U)
    (bi : rpow_at Q e o b i u) (bb : rpow_at Q e o b b h) : am_mul Q e o u h U := by
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have hj := rpow_count powZ
  obtain ⟨m,_,db⟩ := cd_mul w hd hb
  obtain ⟨n,_,dj⟩ := cd_mul w hd hj
  obtain ⟨a,_,trip⟩ := cd_mul w (rc_succ hd three) hj
  have mb := ad_right w law three db am_one_left tj
  have jb := ad_right w law four tj am_one_left lk
  have nm := ag_distrib w jb dj db dk
  have nj := ad_right w law three dj am_one_left trip
  have ib := bezout_translate w mb nm nj
  exact (rpow_add_iff w bi bb ib).mp
    (op_iterated_power w powZ cubeZ (aq_comm w trip (cd_axis w hj)))

/-- Cancel b^(8b) from the cube comparison. The remaining constant
    per step is 2^12 times W^8, independently of the choice of W. -/
theorem op_grid_cost (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (lk : am_mul Q e o l b k) (tj : am_mul Q e o t b j) (dk : am_mul Q e o d k i)
    (hw : rc_count Q e o W) (wb : am_mul Q e o W b G)
    (f8 : am_mul Q e o d l E) (f12 : am_mul Q e o t l F)
    (dp : rpow_at Q e o d F P') (wp : rpow_at Q e o W E T) (product : am_mul Q e o P' T D')
    (powZ : rpow_at Q e o b j z) (powY : rpow_at Q e o G i Y) (powX : rpow_at Q e o d k X')
    (cubeZ : rpow_at Q e o z t U) (cubeX : rpow_at Q e o X' t V)
    (hr : rc_count Q e o R) (rx : am_mul Q e o R V S) (sy : am_mul Q e o S Y L)
    (bound : Within Q e o U L) (bb : rpow_at Q e o b b h)
    (Db : rpow_at Q e o D' b q) (rq : am_mul Q e o R q r) : Within Q e o h r := by
  have hd := rc_succ (count_one w) two
  have hp := op_period_power_count w hd dp
  have ht := op_period_power_count w hw wp
  obtain ⟨u,_,bi,_⟩ := rpow_total w (cd_axis w hb) (rpow_count powY)
  have hu := op_period_power_count w hb bi
  have uh := op_grid_cost_split w two three four hb lk tj dk powZ cubeZ bi bb
  obtain ⟨m,_,tk⟩ := cd_mul w (rc_succ hd three) (rpow_count powX)
  obtain ⟨v,_,pv,_⟩ := rpow_total w (cd_axis w hp) hb
  have left := op_iterated_power w dp pv (am_compose w f12 lk tk)
  have right := op_iterated_power w powX cubeX (aq_comm w tk (cd_axis w (rpow_count powX)))
  have pV := rpow_move w pv am_refl am_refl (rpow_congr w left right am_refl am_refl)
  obtain ⟨n,_,tn,_⟩ := rpow_total w (cd_axis w ht) hb
  have wi := op_iterated_power w wp tn (am_compose w f8 lk dk)
  have nu := (rpow_product w wb wi bi).mp powY
  have vn := (rpow_product w product pV tn).mp Db
  have ru := am_compose w (am_compose w rx vn rq) nu sy
  have hq := op_period_power_count w (count_mul w hp ht product) Db
  exact op_limit_cancel w hu (op_pow_live w nb bi) (op_period_power_count w hb bb)
    (count_mul w hr hq rq) uh (aq_comm w ru (cd_axis w hu)) bound

#print axioms op_grid_cost_split
#print axioms op_grid_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
