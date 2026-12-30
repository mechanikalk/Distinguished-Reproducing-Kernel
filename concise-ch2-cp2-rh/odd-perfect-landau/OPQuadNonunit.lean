import OPQuadGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For a nonunit cofactor j of the prime in the first reading,
    the square condition on m removes j=3, v=3A. The other cases
    all give 12A ≤ jv. Since 2pj < 3A this yields 8p < v. -/
theorem op_quad_nonunit {Z : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q t d f')
    (base : DivisorRead Q e o m c s) (odd : ¬ CountDvd Q e o d m)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v)
    (pv : am_mul Q e o p v s) (pe : IntrinsicSum Q p e q) (op' : ¬ CountDvd Q e o d p)
    (hr : CountPrime Q e o r) (or' : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (ob : ¬ CountDvd Q e o d b) (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (ov : ¬ CountDvd Q e o d v) (div : CountDvd Q e o j v)
    (qv : am_mul Q e o q v Z) (mm : IntrinsicSum Q m m Z) (az : CountDvd Q e o a Z)
    (nj : ¬ SameRow Q j e) (eight : am_mul Q e o l d i) (ip : am_mul Q e o i p z) :
    Smaller Q e o z v := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have hq := rc_succ hp.1 pe
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨x,hx,ta⟩ := cd_mul w ht.1 ha
  obtain ⟨y,_,lx⟩ := cd_mul w hl hx
  obtain ⟨u,_,jv⟩ := cd_mul w hj hv
  have low : Within Q e o y u := by
    rcases cd_decide w hr.1 hq with rq|miss
    · obtain ⟨n,_,tt⟩ := cd_mul w ht.1 ht.1
      exact op_quad_gap w two three four five hr or' pow power ob hp hj pj hv ov div pe qv
        az jv rq tt ta lx
    have av := op_power_cancel w hr pow hq hv miss qv az
    refine op_quad_free w two three four hr pow power hp hj pj nj ov div av jv ta lx ?_
    intro jt vx
    have pt := am_move w pj am_refl jt am_refl
    have tq := op_quad_triple w two three hr or' pow power ob hp op' pt pe
    have td : ¬ CountDvd Q e o t d := fun hit => read_no_back w ⟨e,one,am_one_live w,three⟩
      (divisor_within w ht.1 (roc_live w one two) hit)
    have hit := op_quad_square w two base odd hp hv pv op' ov hq qv mm ht td tq ha
      (am_move w ta am_refl am_refl (am_rev vx))
    have re : ¬ CountDvd Q e o r e := by
      rintro ⟨f'',hf,rf⟩
      exact hr.2.2.1 (factor_one w hr.1 hf rf).1
    have rb := (op_chain_product w hr pow re (am_one_right w (cd_axis w ha)) power
      (readings_unit w).1 power).1
    have rt : ¬ SameRow Q r t := fun eq =>
      rb ⟨p,hp.1,am_move w (aq_comm w pt (cd_axis w ht.1)) (am_rev eq) am_refl am_refl⟩
    exact (multiplicity_support w ht ((multiplicity_power w hr pow t).2 rt)).mp hit am_refl
  obtain ⟨g,hg,db⟩ := cd_mul w hd hb
  obtain ⟨r',_,lg⟩ := cd_mul w hl hg
  have zj := am_compose w ip pj (am_compose w eight db lg)
  have strict := op_growth_three_scale w hl (roc_live w ht.1 four)
    (op_power_odd_bound w two three hr or' pow power db ta) lg lx
  exact (op_bound w hv (count_mul w (count_mul w hl hd eight) hp.1 ip)).resolve_left fun vz =>
    read_no_back w strict (within_trans w low (op_within_mul w hj vz jv (aq_comm w zj (cd_axis w hj))))

#print axioms op_quad_nonunit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
