import ThermalCoupledBand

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

/-- Construct the two mode pairs on the outer and contact radii,
    recovering the same outer ratio independently at both appearances.
    Exhibit a four-factor entropy reading of that very product. -/
theorem thermal_coupled_at (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mp : am_mul Q e o m p e) :
    ∃ T S t u F G a b A N U V h l j,
      PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
      ro_positive Q e o T ∧ ro_positive Q e o S ∧
      IntrinsicSum Q T T t ∧ IntrinsicSum Q S S u ∧ IntrinsicSum Q t u e ∧
      CoupledModes Q e o K L r s m p T S F G a b A N U V ∧
      am_mul Q e o s h k ∧ ro_positive Q e o h ∧
      IntrinsicSum Q A h l ∧ IntrinsicSum Q A A j ∧ EntropyBand Q e o A N l j := by
  obtain ⟨_,_,T,x,W,i,j,B,H,R,_,_,_,_,_,_,pt,outer,_,_,im,_,_,_,_,_,_,top,_⟩ :=
    thermal_peak_modes w k' l' two three five cm nm
  obtain ⟨_,_,T',S,t,u,y,z,i',j',C,I,J,_,_,_,_,_,_,_,_,early,near,_,ps,tt',ss,tu,_,_,
    inner,ip,_⟩ := thermal_contact_fit w k' l' two three five cm nm mp
  have eq := thermal_peak_ratio_unique w top early
  have tt := (ag_rows w eq eq am_refl).mp tt'
  obtain ⟨F,G,a,b,A,N,U,V,pair⟩ := thermal_coupled_exists w outer im inner ip pt ps
  obtain ⟨h,l,g,sh,ph,al,aa,band⟩ := thermal_coupled_band w two three five tt ss tu pair
  exact ⟨T,S,t,u,F,G,a,b,A,N,U,V,h,l,g,top,near,pt,ps,tt,ss,tu,pair,sh,ph,al,aa,band⟩

#print axioms thermal_coupled_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
