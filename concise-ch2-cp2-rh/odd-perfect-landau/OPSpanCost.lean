import OPSpanDonor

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

/-- The smaller quotient i must exceed J². Otherwise
    (p^(J−1))² ≤ S² i² ≤ p^J J^4 contradicts growth. -/
theorem op_span_cost {S F J T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (twelve : am_mul Q e o t l T) (hp : CountPrime Q e o p) (tp : Within Q e o T p)
    (hJ : rc_count Q e o J) (fj : Within Q e o F J) (je : IntrinsicSum Q j e J)
    (pj : rpow_at Q e o p j y) (half : DivisorRead Q e o y c v)
    (py : am_mul Q e o p y x) (ss : am_mul Q e o S S r) (rx : Within Q e o r x)
    (hi : rc_count Q e o i) (si : am_mul Q e o S i v)
    (sq : am_mul Q e o J J g) (ig : Within Q e o i g) : False := by
  have hd := rc_succ (count_one w) two
  have hj := rpow_count pj
  have nj : ¬ SameRow Q j o := by
    intro jo
    have ej := (rc_add_zero w jo).mp (an_swap w je)
    have jt : Within Q e o J t := ⟨d,hd,(ag_rows w ej am_refl am_refl).mp (an_swap w three)⟩
    exact read_no_back w ⟨d,hd,roc_live w (count_one w) two,az_rotate w four two five⟩
      (within_trans w fj jt)
  obtain ⟨k,hk,ke⟩ := (rc_cases hj).resolve_left nj
  have kd := az_rotate w ke two je
  obtain ⟨a,_,pk,_⟩ := rpow_total w (cd_axis w hp.1) hk
  have pa := (rpow_step w pk ke).mp pj
  have ha := op_period_power_count w hp.1 pk
  obtain ⟨hy,_,hv⟩ := count_read_counts w half.2
  have hx := count_mul w hp.1 hy py
  have nx := aq_live w py hp.2.1 half.1
  have hg := count_mul w hJ hJ sq
  obtain ⟨A,_,yy⟩ := cd_mul w hy hy
  obtain ⟨B,_,vv⟩ := cd_mul w hv hv
  obtain ⟨C,hC,ii⟩ := cd_mul w hi hi
  obtain ⟨G,hG,gg⟩ := cd_mul w hg hg
  obtain ⟨E,_,xg⟩ := cd_mul w hx hG
  have ax := op_reassociate w (aq_comm w pa (cd_axis w ha)) py yy
  have bv := aq_quad w si si ss ii vv
  have yv := op_sum_bound w half
  have ab := op_mul_limits w hv hy yv yv yy vv
  have cg := op_mul_limits w hg hi ig ig ii gg
  have ae := within_trans w ab (op_mul_limits w hx hC rx cg bv xg)
  have ag := op_limit_cancel w hx nx ha hG (aq_comm w ax (cd_axis w hx)) xg ae
  exact read_no_back w (op_span_growth w two three four five twelve hp.1 tp hJ kd fj pk sq gg) ag

#print axioms op_span_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
