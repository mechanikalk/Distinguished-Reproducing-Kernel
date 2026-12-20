import AbcRaisedBudget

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

variable {H D' T Y V A B R : X}

/-- A failed reading with coefficient H gives a failed reading with
    coefficient H^d even at the larger input rq = sg. The two successor
    indices satisfy L = (k+1)d because j = kd+t and d = t+1. -/
theorem abc_raised_compare (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ht : rc_count Q e o t) (td : IntrinsicSum Q t e d)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (cq : am_mul Q e o c q z) (rq : am_mul Q e o r q h)
    (ct : rpow_at Q e o c t v) (qv : Within Q e o q v)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) (HD : rpow_at Q e o H d D')
    (kd : am_mul Q e o k d u) (ut : IntrinsicSum Q u t j)
    (old : AbcReading Q e o c r k H A B R) (ex : Smaller Q e o R A)
    (raised : AbcReading Q e o z h j D' T Y V) : Smaller Q e o V T := by
  obtain ⟨ck,⟨l,kl,rl⟩,HB⟩ := old
  obtain ⟨zj,⟨L,jL,hL⟩,DY⟩ := raised
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  have hd := rc_succ ht td
  have hl := rc_succ (rpow_count ck) kl
  obtain ⟨I,_,ld⟩ := cd_mul w hl hd
  have uL := (rc_add_step w td ut).mpr jL
  have lL := am_move w ld am_refl am_refl
    ((an_group w).single (ad_right w (an_group w) kl kd am_one_left ld) uL)
  have hA := abc_power_count w hc ck
  have nA := abc_power_live w hc nc ck
  have hB := abc_power_count w hr rl
  have nB := abc_power_live w hr nr rl
  have hR := count_mul w hH hB HB
  have nR := aq_live w HB nH nB
  obtain ⟨X',Ad,hX,_⟩ := abc_power w hA nA hd
  obtain ⟨J,Rd,hJ,_⟩ := abc_power w hR nR hd
  obtain ⟨F,Bd,_⟩ := abc_power w hB nB hd
  obtain ⟨p,qL,hp,np,_⟩ := abc_power w hq nq (rpow_count hL)
  have Jp := am_compose w ((rpow_product w HB HD Bd).mp Rd)
    ((rpow_product w rq (abc_power_iterate w rl Bd lL) qL).mp hL) DY
  obtain ⟨S,_,Xp⟩ := cd_mul w hX hp
  have vs := (abc_dilate w hJ hX hp np
    (aq_comm w Jp (cd_axis w hp)) (aq_comm w Xp (cd_axis w hp))).mp
    (abc_power_strict w hR nR hA nA ex (roc_live w ht td) Rd Ad)
  have st := abc_raised_budget w hc nc hq nq cq ct qv ck Ad kd ut jL qL Xp zj
  exact (abc_order w (abc_power_count w (count_mul w hc hq cq) zj)
    (count_mul w hJ hp Jp)).resolve_left (fun tv => read_no_back w vs (within_trans w st tv))

#print axioms abc_raised_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
