import AbcLayerLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c d t r T : X}

/-- Every doubling of the exponent squares the previous output y.
    Its gap from the unit is multiplied by y+1, which is even since
    a prime dividing a power already divides the base. -/
theorem abc_late_gap (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ha : rc_count Q e o a) (ea : Smaller Q e o e a)
    (odd : ¬ CountDvd Q e o d a) (dr : rpow_at Q e o d t r)
    (rr : IntrinsicSum Q r r T) (ac : rpow_at Q e o a T c) :
    ∃ b, rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ IntrinsicSum Q e b c ∧ CountDvd Q e o T b := by
  have pd := abc_leg_two_prime w two
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,tl⟩ := plus t e
  have dT := rpow_succ dr tl ((ri_double w two).mpr rr)
  refine rpow_induct dT (fun _ j => ∀ x, rpow_at Q e o a j x →
    ∃ b, rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ IntrinsicSum Q e b x ∧ CountDvd Q e o j b)
    ?_ ?_ c ac
  · intro _ j _ je x ax
    obtain ⟨b,hb,nb,eb⟩ := ea
    have same := rpow_congr w (rpow_one w (cd_axis w ha)) ax am_refl (am_rev je)
    exact ⟨b,hb,nb,(ag_rows w am_refl am_refl same).mp eb,
      b,hb,am_move w am_one_left (am_rev je) am_refl am_refl⟩
  intro _ _ i j di prev _ dj x ax
  obtain ⟨y,_,ay,_⟩ := rpow_total w (cd_axis w ha) (abc_power_count w pd.1 di)
  obtain ⟨g,hg,ng,eg,ig⟩ := prev y ay
  have yy := (rpow_add_iff w ay ay ((ri_double w two).mp dj)).mp ax
  have hy := abc_power_count w ha ay
  have oy : ¬ CountDvd Q e o d y := fun dy => odd (abc_prime_of_power w pd ha ay dy)
  obtain ⟨v,q,hv,vv,qe⟩ := (abc_lift_parity w two hy).mp oy
  obtain ⟨h,ye⟩ := plus y e
  have hh := rc_succ hy ye
  have dq : CountDvd Q e o d q := ⟨v,hv,(ri_double w two).mpr vv⟩
  have dh := cd_add w dq (cd_self w pd.1) (az_rotate w qe two ye)
  obtain ⟨b,hb,gh⟩ := cd_mul w hg hh
  exact ⟨b,hb,aq_live w gh ng (roc_live w hy ye),
    abc_square_difference w (count_one w) hy eg (an_swap w ye) am_one_left yy gh,
    abc_dvd_product w dh ig dj (aq_comm w gh (cd_axis w hh))⟩

#print axioms abc_late_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
