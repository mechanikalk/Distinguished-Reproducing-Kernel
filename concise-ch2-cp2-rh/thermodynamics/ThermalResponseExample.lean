import ThermalResponse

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

/-- Compare the positive readings at (3,1) and (4,1).
    This supplies an actual strict change, within every solution. -/
theorem thermal_response_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) :
    ∃ d T Y B Z x W E N U S y b z X₁ X₂ A C V, IntrinsicSum Q s e d ∧
      am_mul Q e o s T e ∧ am_mul Q e o d S e ∧
      ModeReading Q e o K L s e Y B Z ∧ ModeReading Q e o K L d e y b z ∧
      ChannelPair Q e o r s T Y B x W U ∧ ChannelPair Q e o r s S y b X₁ X₂ V ∧
      IntrinsicSum Q x W E ∧ am_mul Q e o x W N ∧ am_mul Q e o T E U ∧
      IntrinsicSum Q X₁ X₂ A ∧ am_mul Q e o X₁ X₂ C ∧ am_mul Q e o S A V ∧
      ro_positive Q e o S ∧ ro_positive Q e o V ∧
      ro_less Q e o S T ∧ ro_less Q e o V U := by
  obtain ⟨d,sd⟩ := (an_group w).reversible.toProbeSum.total s e
  have one := count_one w
  have cs := rc_succ (rc_succ one two) three
  have rs := roc_next w three
  obtain ⟨T,Y,B,Z,x,W,E,N,U,st,_,_,read,_,py,pb,_,_,_,px,pw,pair,xw,prod,te,_⟩ :=
    thermal_response w k' l' two three cs one (am_one_live w) two rs
  obtain ⟨S,y,b,z,X₁,X₂,A,C,V,ds,ps,_,read',_,py',pb',_,_,_,px',pw',pair',sum,mul,sa,_,_,pv,_⟩ :=
    thermal_response w k' l' two three (rc_succ cs sd) one (am_one_live w) two
      (ro_trans w rs (roc_next w sd))
  obtain ⟨p,sp,_⟩ := am_total w (ad_axis w st) S
  have high : ro_less Q e o p e := ⟨S,ps,ad_right w (an_group w) sd sp am_one_left ds⟩
  have pos := ro_rise w (ro_rise w (ro_unit w).1 (ro_unit w) two).1 (ro_unit w) three
  have lt := (ro_dilate w pos sp st).mpr high
  have cv := (thermal_secant w two py' pb' px' pw' pair' py pb px pw pair).2.1.mp lt
  exact ⟨d,T,Y,B,Z,x,W,E,N,U,S,y,b,z,X₁,X₂,A,C,V,sd,st,ds,read,read',pair,pair',
    xw,prod,te,sum,mul,sa,ps,pv,lt,cv⟩

#print axioms thermal_response_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
