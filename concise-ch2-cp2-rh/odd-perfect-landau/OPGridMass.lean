import OPGridScale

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

/-- At every positive square b there is a divisor c of (4b)!
    absent prime by prime from the column, with b^b ≤ c³ · a^b.
    The cost a has already been fixed independently of b. -/
theorem op_grid_mass (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (scale : OPGridScale Q e o d t l a)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (square : am_mul Q e o n n b)
    (lk : am_mul Q e o l b k) (fac : OPFact Q e o k s)
    (bb : rpow_at Q e o b b h) (ab : rpow_at Q e o a b q) :
    ∃ c r u, OPSilent Q e o c ∧ CountDvd Q e o c s ∧ rpow_at Q e o c t r ∧
      am_mul Q e o r q u ∧ Within Q e o h u := by
  obtain ⟨U,V,W,E,F,A,T,ll,ul,dv,f8,f12,dp,wp,product⟩ := scale
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨f',five⟩ := (an_group w).reversible.toProbeSum.total l e
  have hb := count_mul w hn hn square
  have hk := count_mul w hl hb lk
  have hu := count_mul w hl hl ll
  have hw := count_mul w hd (count_mul w hu hl ul) dv
  have ha := count_mul w (op_period_power_count w hd dp) (op_period_power_count w hw wp) product
  obtain ⟨m,hm,dn⟩ := cd_mul w hd hn
  have mm := aq_quad w (op_four w two three four) square dn dn lk
  obtain ⟨j,hj,tj⟩ := cd_mul w ht hb
  obtain ⟨i,hi,dk⟩ := cd_mul w hd hk
  obtain ⟨J,hJ,uk⟩ := cd_mul w hu hk
  obtain ⟨G,hG,dj⟩ := cd_mul w hd hJ
  have wb := am_compose w dv (am_compose w ul lk uk) dj
  obtain ⟨z,_,powZ,_⟩ := rpow_total w (cd_axis w hb) hj
  have hz := op_period_power_count w hb powZ
  have bj := an_swap w (ad_right w (an_group w) four tj am_one_left lk)
  have zs := op_grid_tail w hb bj fac powZ
  obtain ⟨x,_,powX,_⟩ := rpow_total w (cd_axis w hd) hk
  obtain ⟨y,_,cubeX,_⟩ := rpow_total w (rpow_axis w powX) ht
  obtain ⟨Y,_,powY,_⟩ := rpow_total w (cd_axis w hG) hi
  obtain ⟨Z,_,cubeZ,_⟩ := rpow_total w (cd_axis w hz) ht
  obtain ⟨c,r,S,L,hc,cs,cr,rx,sy,bound⟩ := op_grid_partition w two three four five ll hm
    (aq_live w dn (roc_live w (count_one w) two) nn) mm uk dj dk fac hz zs cubeZ powX cubeX powY
  have hr := op_period_power_count w hc.1 cr
  obtain ⟨u,_,rq⟩ := cd_mul w hr (op_period_power_count w ha ab)
  exact ⟨c,r,u,hc,cs,cr,rq,op_grid_cost w two three four hb (aq_live w square nn nn)
    lk tj dk hw wb f8 f12 dp wp product powZ powY powX cubeZ cubeX hr rx sy bound bb ab rq⟩

#print axioms op_grid_mass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
