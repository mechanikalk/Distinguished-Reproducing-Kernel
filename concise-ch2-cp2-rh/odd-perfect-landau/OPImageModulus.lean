import OPImageFar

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

/-- An image containing both a missed row and the given immediate
    image must be the whole counting set. -/
theorem op_image_coprime (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (cover : CountCover Q e o q)
    (miss : ¬ CountDvd Q e o q a) : CountCoprime Q e o a q := by
  intro c hc ca cq
  rcases cover.2.2 c hc ((count_image_order w hq).mp cq) with back|top
  · exact (miss (back ca)).elim
  exact (count_image_top w hc).mp top

theorem op_image_cancel (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (cover : CountCover Q e o q)
    (ha : rc_count Q e o a) (miss : ¬ CountDvd Q e o q a)
    (ab : am_mul Q e o a b c) (hb : rc_count Q e o b)
    (qc : CountDvd Q e o q c) : CountDvd Q e o q b := by
  obtain ⟨p,_,aq⟩ := cd_mul w ha hq
  have pc := crt_product_dvd w ha hq aq (op_image_coprime w hq cover miss) ⟨b,hb,ab⟩ qc
  exact op_unscale w (fun ao => miss (cd_zero w hq ao)) hq aq ab pc

/-- Each new factor is below the generator, so cancellation keeps
    the common multiple outside the immediate image. -/
theorem op_image_modulus (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (cover : CountCover Q e o q)
    (hm : rc_count Q e o m) (mq : Smaller Q e o m q) :
    ∃ v, rc_count Q e o v ∧ (¬ CountDvd Q e o q v) ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d m → CountDvd Q e o d v := by
  refine rc_induct hm (fun a => (¬ Within Q e o q a) →
    ∃ v, rc_count Q e o v ∧ (¬ CountDvd Q e o q v) ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d a → CountDvd Q e o d v)
    ?_ ?_ (read_no_back w mq)
  · intro a ao _
    refine ⟨e,count_one w,?_,?_⟩
    · rintro ⟨j,hj,qj⟩
      exact cover.2.1 ((count_image_top w hq).mpr (factor_one w hq hj qj).1)
    rintro d hd nd ⟨v,hv,dv⟩
    have sum := (ag_rows w am_refl am_refl ao).mp dv
    exact (nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hv) sum).1).elim
  intro a b ha ih ab outside
  obtain ⟨v,hv,miss,prev⟩ := ih (fun qa => outside (within_trans w qa ⟨e,count_one w,ab⟩))
  have hb := rc_succ ha ab
  have qb : ¬ CountDvd Q e o q b := fun hit => outside (divisor_within w hq (roc_live w ha ab) hit)
  obtain ⟨t,ht,bv⟩ := cd_mul w hb hv
  refine ⟨t,ht,fun qt => miss (op_image_cancel w hq cover hb qb bv hv qt),?_⟩
  rintro d hd nd ⟨u,hu,du⟩
  rcases rc_cases hu with uo|⟨c,hc,cu⟩
  · have db := (rc_add_zero w uo).mp du
    exact ⟨v,hv,am_move w bv (am_rev db) am_refl am_refl⟩
  obtain ⟨y,dc⟩ := (an_group w).reversible.toProbeSum.total d c
  have ya := rc_injective w ((rc_add_step w cu dc).mp du) ab am_refl
  have bound : Within Q e o d a := ⟨c,hc,(ag_rows w am_refl am_refl ya).mp dc⟩
  exact cd_trans w (prev d hd nd bound) ⟨b,hb,aq_comm w bv (cd_axis w hv)⟩

#print axioms op_image_coprime
#print axioms op_image_cancel
#print axioms op_image_modulus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
