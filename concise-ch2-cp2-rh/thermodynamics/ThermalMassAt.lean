import ThermalMassFamily
import ThermalMassIdentity
import ThermalCoupledAt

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

/-- At the two greatest fitting ratios, the actual common-output
    total and the product of the four form diagonals have opposite
    scale factors. The common denominator is recovered from the peak. -/
theorem thermal_mass_at (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k) (six : am_mul Q e o s r g)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    (gg : am_mul Q e o g g H)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mp : am_mul Q e o m p e)
    (outer : PeakRatio Q e o K L r s m T) (inner : PeakRatio Q e o K L r s p S)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V) :
    ∃ h n X₁ B₁ Z₁ X₂ B₂ Z₂ Z,
      IntrinsicSum Q m e h ∧ IntrinsicSum Q h h n ∧ rc_count Q e o n ∧
      am_mul Q e o n T m ∧ am_mul Q e o n S e ∧
      ModeReading Q e o K L n m X₁ B₁ Z₁ ∧ ModeReading Q e o K L n e X₂ B₂ Z₂ ∧
      am_mul Q e o Z₁ Z₂ Z ∧ ro_positive Q e o Z ∧
      (∀ v, EmittedProduct Q e o K L n m e
        (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v →
        ro_positive Q e o v ∧ ro_less Q e o v Z) ∧
      (∃ v, EmittedProduct Q e o K L n m e
        (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v ∧
        ro_positive Q e o v ∧ ro_less Q e o v Z) ∧
      (∀ t, (∀ v, EmittedProduct Q e o K L n m e
        (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v → RadialLe Q e o v t) ↔
        RadialLe Q e o Z t) ∧
      (∃ t u, am_mul Q e o H Z t ∧ am_mul Q e o s t u ∧ IntrinsicSum Q G u s) ∧
      ∃ z l i y j, am_mul Q e o s F z ∧ IntrinsicSum Q z c l ∧
        am_mul Q e o d Z i ∧ am_mul Q e o l i e ∧ am_mul Q e o d F y ∧
        am_mul Q e o y y j ∧ am_mul Q e o j Z N := by
  obtain ⟨h,n,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mh,hh,cn,atm,ase,top,near,_⟩ :=
    thermal_contact_fit w k' l' two three five cm nm mp
  have tm := am_move w atm am_refl (thermal_peak_ratio_unique w outer top) am_refl
  have se := am_move w ase am_refl (thermal_peak_ratio_unique w inner near) am_refl
  obtain ⟨X₁,B₁,Z₁,X₂,B₂,Z₂,Z,_,_,_,_,first,last,_,_,prod,pz,_,_,
    cov,law,win,cov',law',win',_,_,all⟩ :=
    thermal_mass_family w k' l' two three cm nm mh hh
  obtain ⟨strict,close,sup⟩ := all _ _ cov law win cov' law' win'
  obtain ⟨v,_,hit,_⟩ := close e (ro_unit w)
  exact ⟨h,n,X₁,B₁,Z₁,X₂,B₂,Z₂,Z,mh,hh,cn,tm,se,first,last,prod,pz,strict,⟨v,hit,strict v hit⟩,sup,
    thermal_mass_identity w k' l' two three five six four nine gg cm nm mp mh hh tm se
      pair first last prod⟩

#print axioms thermal_mass_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
