import BranchReadPower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- Multiplication by a positive row preserves positivity at every
    recovered power, including the initial unit. -/
theorem branch_positive_power (w : rw_marked Q e o f M D P)
    (ha : ro_positive Q e o a) (ax : rpow_at Q e o a d x) : ro_positive Q e o x := by
  refine rpow_induct ax (fun _ u => ro_positive Q e o u) ?_ ?_
  · exact fun _ _ _ ue => ro_pos_transfer w (ro_unit w) (am_rev ue)
  exact fun _ _ _ _ _ h _ prod => ro_times w ha h prod

/-- Cancel the positive square at each doubling. Carry the count in
    the induction so no enumeration of the alternatives is needed. -/
theorem branch_power_cancel (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (power : rpow_at Q e o t n d) :
    rc_count Q e o d ∧ ∀ a b x y, ro_positive Q e o a → ro_positive Q e o b →
      rpow_at Q e o a d x → rpow_at Q e o b d y → SameRow Q x y → SameRow Q a b := by
  refine rpow_induct power (fun _ m => rc_count Q e o m ∧ ∀ a b x y,
    ro_positive Q e o a → ro_positive Q e o b → rpow_at Q e o a m x →
      rpow_at Q e o b m y → SameRow Q x y → SameRow Q a b) ?_ ?_
  · intro _ m _ me
    have he : rc_count Q e o e :=
      rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
    refine ⟨branch_count_row w he (am_rev me),?_⟩
    intro a b x y ha hb ax by' xy
    have xa := rpow_congr w ax (rpow_one w (am_star_axis w (ro_self w ha.1))) am_refl me
    have yb := rpow_congr w by' (rpow_one w (am_star_axis w (ro_self w hb.1))) am_refl me
    exact am_trans (am_rev xa) (am_trans xy yb)
  intro _ _ _ _ _ ih _ prod
  have kk := ad_right w (an_group w) two am_one_left am_one_left prod
  refine ⟨branch_add w ih.1 ih.1 kk,?_⟩
  intro a b x y ha hb ax by' xy
  obtain ⟨u,_,au,_⟩ := rpow_total w (am_star_axis w (ro_self w ha.1)) ih.1
  obtain ⟨v,_,bv,_⟩ := rpow_total w (am_star_axis w (ro_self w hb.1)) ih.1
  exact ih.2 a b u v ha hb au bv
    (branch_positive_eq w (branch_positive_power w ha au) (branch_positive_power w hb bv)
      ((rpow_add_iff w au au kk).mp ax) ((rpow_add_iff w bv bv kk).mp by') xy)

/-- Among the positive tables over a given input at a given doubling
    depth there is at most one possible table. -/
theorem branch_positive_unique (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R T U, level d R T → level d R U → pos T → pos U → equal T U := by
  intro equal pos move stage level t n d two power R T U
  rintro ⟨_,x,ex,s,a,ea,ax⟩ ⟨_,y,ey,r,b,eb,by'⟩ h k
  have ha : ro_positive Q e o a :=
    ⟨(branch_hit w ee s ea).mp h.2,(branch_action w ee s ea).2.1⟩
  have hb : ro_positive Q e o b :=
    ⟨(branch_hit w ee r eb).mp k.2,(branch_action w ee r eb).2.1⟩
  exact (branch_same_scale w s r ea eb).mpr ((branch_power_cancel w two power).2 a b x y
    ha hb ax by' (fun i => (ex i).symm.trans (ey i)))

#print axioms branch_positive_power
#print axioms branch_power_cancel
#print axioms branch_positive_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
