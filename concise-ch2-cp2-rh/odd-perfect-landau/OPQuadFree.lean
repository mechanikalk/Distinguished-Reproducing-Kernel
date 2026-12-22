import OPQuadSquare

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

/-- When the full power divides v, each of j and v/A reaches
    three. If they are not both three, their product reaches twelve. -/
theorem op_quad_free {L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e L)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (power : DivisorRead Q e o a h b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b) (nj : ¬ SameRow Q j e)
    (ov : ¬ CountDvd Q e o d v) (div : CountDvd Q e o j v)
    (av : CountDvd Q e o a v) (jv : am_mul Q e o j v u)
    (ta : am_mul Q e o t a i) (li : am_mul Q e o L i c)
    (miss : SameRow Q j t → ¬ SameRow Q v i) : Within Q e o c u := by
  have ha := (count_read_counts w power.2).1
  have hd := rc_succ (count_one w) two
  have diff : ¬ SameRow Q v a := by
    intro va
    have free : ¬ CountDvd Q e o r e := by
      rintro ⟨i',hi,ri⟩
      exact hr.2.2.1 (factor_one w hr.1 hi ri).1
    have ae := am_one_right w (cd_axis w ha)
    have rb := (op_chain_product w hr pow free ae power (readings_unit w).1 power).1
    exact nj (op_pure_unit w hr pow hj (cd_move w div am_refl va)
      (fun hit => rb (cd_trans w hit ⟨p,hp.1,aq_comm w pj (cd_axis w hj)⟩)))
  have ht := rc_succ hd three
  have oj : ¬ CountDvd Q e o d j := fun dj => ov (cd_trans w dj div)
  have tj := op_odd_multiple w two three (count_one w) oj ⟨j,hj,am_one_left⟩
    nj (am_one_right w (cd_axis w ht))
  have hi := count_mul w ht ha ta
  have iv := op_odd_multiple w two three ha ov av diff ta
  have hl := rc_succ ht four
  rcases hs_row_cases w j t with jt|other
  · obtain ⟨g,hg,ig⟩ := iv
    have ag := cd_diff w ha hg ⟨t,ht,aq_comm w ta (cd_axis w ha)⟩ av ig
    have ng : ¬ SameRow Q g o := fun go => miss jt (am_rev ((rc_add_zero w go).mp ig))
    obtain ⟨m,_,la⟩ := cd_mul w hl ha
    obtain ⟨n,_,lt⟩ := cd_mul w hl ht
    have mv := (op_shift w (ad_right w (an_group w) four ta am_one_left la) ig).mpr
      (divisor_within w ha ng ag)
    have tm := az_exchange w lt (aq_comm w lt (cd_axis w ht)) ta la li
    exact op_within_mul w ht mv tm (am_move w jv jt am_refl am_refl)
  obtain ⟨g,hg,tg⟩ := tj
  have ng : ¬ SameRow Q g o := fun go => other (am_rev ((rc_add_zero w go).mp tg))
  obtain ⟨x,hx,xe⟩ := (rc_cases hg).resolve_left ng
  have lj : Within Q e o L j := ⟨x,hx,bezout_translate w (an_swap w xe) four tg⟩
  exact op_mul_limits w hj hi lj iv li jv

#print axioms op_quad_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
