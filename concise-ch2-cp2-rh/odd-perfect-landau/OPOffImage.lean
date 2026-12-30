import OPCubeWeight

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

/-- Skip every row of the immediate image. The remaining positive
    counts through any bound have a common multiple outside that image. -/
theorem op_off_modulus (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (cover : CountCover Q e o p) (hm : rc_count Q e o m) :
    ∃ v, rc_count Q e o v ∧ (¬ CountDvd Q e o p v) ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d m →
        (¬ CountDvd Q e o p d) → CountDvd Q e o d v := by
  refine rc_induct hm (fun a =>
    ∃ v, rc_count Q e o v ∧ (¬ CountDvd Q e o p v) ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d a →
        (¬ CountDvd Q e o p d) → CountDvd Q e o d v) ?_ ?_
  · intro a ao
    refine ⟨e,count_one w,?_,?_⟩
    · rintro ⟨j,hj,pj⟩
      exact cover.2.1 ((count_image_top w hp).mpr (factor_one w hp hj pj).1)
    rintro d hd nd ⟨v,hv,dv⟩ _
    have sum := (ag_rows w am_refl am_refl ao).mp dv
    exact (nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hv) sum).1).elim
  intro a b ha ih ab
  obtain ⟨v,hv,miss,prev⟩ := ih
  have hb := rc_succ ha ab
  rcases cd_decide w hp hb with hit|free
  · refine ⟨v,hv,miss,?_⟩
    intro d hd nd db pd
    rcases odd_upper w ab db with da|same
    · exact prev d hd nd da pd
    exact (pd (cd_move w hit am_refl (am_rev same))).elim
  obtain ⟨t,ht,bv⟩ := cd_mul w hb hv
  refine ⟨t,ht,fun pt => miss (op_image_cancel w hp cover hb free bv hv pt),?_⟩
  intro d hd nd db pd
  rcases odd_upper w ab db with da|same
  · exact cd_trans w (prev d hd nd da pd) ⟨b,hb,aq_comm w bv (cd_axis w hv)⟩
  exact ⟨v,hv,am_move w bv (am_rev same) am_refl am_refl⟩

/-- Choose a row in the immediate image that agrees with x modulo
    every positive count through m outside the image. -/
theorem op_off_choice (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (cover : CountCover Q e o p) (hm : rc_count Q e o m) :
    ∃ v, rc_count Q e o v ∧ Smaller Q e o x v ∧ Smaller Q e o m v ∧ CountDvd Q e o p v ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d m →
        (¬ CountDvd Q e o p d) → CongruentCount Q e o d x v := by
  obtain ⟨u,hu,miss,all⟩ := op_off_modulus w hp cover hm
  have nu : ¬ SameRow Q u o := fun uo => miss (cd_zero w hp uo)
  obtain ⟨h,v,_,uh,xh,hv,xv,mv,vo⟩ := op_image_congruence w hx (rc_null am_refl)
    hp np hu nu (op_image_coprime w hp cover miss) hm
  refine ⟨v,hv,xv,mv,residue_zero_dvd w hp vo,?_⟩
  intro d hd nd dm pd
  obtain ⟨k,hk,dk⟩ := cd_trans w (all d hd nd dm pd) uh
  exact residue_add_multiple w hx hd nd hk dk xh

#print axioms op_off_modulus
#print axioms op_off_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
