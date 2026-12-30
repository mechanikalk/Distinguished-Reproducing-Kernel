import ThermalPeakModes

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

/-- At a peak at least as large as count a, the original tail test
    is exactly a strict comparison with the greatest fitting ratio.
    This compares the actual two modes, including the converse. -/
theorem thermal_peak_threshold (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (ca : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (le : RadialLe Q e o a m) (best : PeakRatio Q e o K L r s m T) :
    ∃ S d, am_mul Q e o a S b ∧ ro_positive Q e o S ∧ IntrinsicSum Q b b d ∧
      (AmplitudeDecay Q e o K L a b ↔ ro_less Q e o d a) ∧
      (AmplitudeDecay Q e o K L a b ↔ ModesWithin Q e o K L r s m S) ∧
      (AmplitudeDecay Q e o K L a b ↔ ro_less Q e o S T) := by
  obtain ⟨S,h,d,ps,as',only,sh,bd,test,limit⟩ := thermal_temperature w k' l' ca cb na nb
  obtain ⟨_,fits,inside⟩ := thermal_mode_reach w k' l' two three five ca cb nb bd le
  have recovered : ro_less Q e o d a ↔ ModesWithin Q e o K L r s m S := by
    refine ⟨?_,fun hit => fits.mpr ⟨S,as',hit⟩⟩
    intro low
    obtain ⟨P',ap,X',W',p',q',A',G',N',geo,lp,lq⟩ := fits.mp low
    obtain ⟨u,v,g,t,t',y,z,i,j,l,i',j',l',rp,rest⟩ := geo
    exact ⟨X',W',p',q',A',G',N',⟨u,v,g,t,t',y,z,i,j,l,i',j',l',
      am_move w rp am_refl ((only _).mp ap) am_refl,rest⟩,lp,lq⟩
  obtain ⟨_,_,T',x,W,p,q,A,G,N,u,t,_,_,_,_,pt,first,_,_,pm,_,tt,ut,_,pos,_,_,unique,_⟩ :=
    thermal_peak_modes w k' l' two three five cm nm
  have eq := unique T best
  refine ⟨S,d,as',ps,bd,test,test.trans recovered,?_,?_⟩
  · intro passes
    obtain ⟨y,z,i,j,B,H,R,second,_⟩ := recovered.mp (test.mp passes)
    have im := (inside _ _ _ _ _ _ _ _ as' second).2
    have lt := (thermal_mode_radius_order w two second first).1.mp
      (ro_lt_rows w im am_refl (am_rev pm))
    exact ro_lt_rows w lt am_refl (am_rev eq)
  intro st
  have step := ro_lt_rows w st am_refl eq
  exact limit.mpr (ro_trans w (thermal_add_lt w step step sh tt) ⟨t,pos,ut⟩)

#print axioms thermal_peak_threshold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
