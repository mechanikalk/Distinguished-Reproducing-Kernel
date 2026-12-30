import ThermalModeMaximum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The measured first spread recovers the positive count gap a−2b.
    In particular the first radius is strictly below count a. -/
theorem thermal_mode_range (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (atb : am_mul Q e o a T b)
    (geo : ModeGeometry Q e o K L r s T x W p q A G N) :
    ro_less Q e o d a ∧ ro_less Q e o p a := by
  obtain ⟨ep,_,_,_,_,px,_,_,_,u,_,_,t,_,rt,_,_,ut,xt,_⟩ := thermal_geometry_read w geo
  have au := raq_cross w rt atb (thermal_twice w two bd)
  have ae := am_one_right w (ad_axis w atb)
  obtain ⟨l,alt,_⟩ := am_total w (ad_axis w atb) t
  have dl := ag_distrib w ut au alt ae
  have na : ¬ SameRow Q a o := fun az => nb ((am_zero w atb).mpr (.inl az))
  have pa : ro_positive Q e o a := ⟨roc_nonnegative w ca,na⟩
  have pl := ro_times w pa (inverse_positive w px xt) alt
  have low : ro_less Q e o d a := ⟨l,pl,dl⟩
  obtain ⟨g,cg,ng,dg⟩ := (roc_gap w (count_add w cb cb bd) ca).mp low
  have cl := count_move w cg ((an_group w).cancel dg dl am_refl)
  obtain ⟨h,ch,eh⟩ := thermal_count_before w cl pl
  have xl := raq_cross w alt xt ae
  have el : RadialLe Q e o e l := ⟨h,roc_nonnegative w ch,eh⟩
  have xa := thermal_le_scale w px.1 el (am_one_right w (ad_axis w xt)) xl
  exact ⟨low,thermal_strict_weak w (roc_next w (an_swap w ep)) xa⟩

/-- Test for a pair fitting within squared radius m. As soon as m
    reaches count a, the test is equivalent to the temperature test
    on the amplitudes. All the witnesses are strictly inside. -/
theorem thermal_mode_reach (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (am' : RadialLe Q e o a m) :
    (AmplitudeDecay Q e o K L a b ↔ ro_less Q e o d a) ∧
    (ro_less Q e o d a ↔ ∃ T, am_mul Q e o a T b ∧ ModesWithin Q e o K L r s m T) ∧
    ∀ T x W p q A G N, am_mul Q e o a T b → ModeGeometry Q e o K L r s T x W p q A G N →
      ro_less Q e o q p ∧ ro_less Q e o p m := by
  have test := (thermal_double w k' l' ca cb bd).trans
    (thermal_sharp w k' l' ca (count_add w cb cb bd)
      (ro_rise w (roc_nonnegative w cb) ⟨roc_nonnegative w cb,nb⟩ bd).2)
  have inside : ∀ T x W p q A G N, am_mul Q e o a T b →
      ModeGeometry Q e o K L r s T x W p q A G N →
      ro_less Q e o q p ∧ ro_less Q e o p m := by
    intro T x W p q A G N atb geo
    have na : ¬ SameRow Q a o := fun az => nb ((am_zero w atb).mpr (.inl az))
    have pa : ro_positive Q e o a := ⟨roc_nonnegative w ca,na⟩
    have pt := (ro_pos_iff w).mpr ((ro_dilate w pa
      (am_zero_right w (ad_axis w atb)) atb).mpr
      ((ro_pos_iff w).mp ⟨roc_nonnegative w cb,nb⟩))
    exact ⟨(thermal_outer_mode w two three geo pt).2.1,
      thermal_strict_weak w (thermal_mode_range w two ca cb nb bd atb geo).2 am'⟩
  refine ⟨test,⟨?_,?_⟩,inside⟩
  · intro low
    obtain ⟨T,x,W,p,q,A,G,N,atb,_,geo,_⟩ :=
      thermal_law_sample w k' l' two three five ca cb nb bd low
    obtain ⟨qp,pm⟩ := inside _ _ _ _ _ _ _ _ atb geo
    exact ⟨T,atb,x,W,p,q,A,G,N,geo,thermal_weak pm,thermal_weak (ro_trans w qp pm)⟩
  rintro ⟨_,atb,_,_,_,_,_,_,_,geo,_⟩
  exact (thermal_mode_range w two ca cb nb bd atb geo).1

#print axioms thermal_mode_range
#print axioms thermal_mode_reach
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
