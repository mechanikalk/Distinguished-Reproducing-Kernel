import ThermalObservation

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

/-- Expose the two raw energy readings, their sum and the product
    of the two second forms in one retained observation. No weights,
    balance, or order between observations enter this record. -/
def SpreadReport (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (r s k i m p T S D C V G : X) : Prop :=
  ∃ E' x z A N U l h F a b,
    RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h ∧
    CoupledModes Q e o K L r s m p T S F G a b A N U V ∧
    (∃ y b c d F H R I, ModeGeometry Q e o K L r s T y b c d F H R ∧
      SameRow Q c m ∧ IntrinsicSum Q y b I ∧ am_mul Q e o T I D) ∧
    (∃ y b c d F H R I, ModeGeometry Q e o K L r s S y b c d F H R ∧
      SameRow Q c p ∧ IntrinsicSum Q y b I ∧ am_mul Q e o S I C)

/-- Apply the same two weights to a pair of readings. -/
def SpreadMix (Q : X → X → Prop) (e o u v m p E : X) : Prop :=
  ∃ x y, am_mul Q e o u m x ∧ am_mul Q e o v p y ∧ IntrinsicSum Q x y E

theorem thermal_spread_report (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (ci : rc_count Q e o i) (ni : ¬ SameRow Q i o) :
    ∃ m p T S D C V G, SpreadReport Q e o K L r s k i m p T S D C V G := by
  obtain ⟨E',x,z,m,p,T,S,A,N,U,V,l,h,one⟩ :=
    thermal_observation_exists w ee kc lp two three five ci ni
  obtain ⟨F,G,a,b,pair⟩ := one.2.2.2.1
  have full := pair
  obtain ⟨y,W,g,j,B,H,R,y',W',g',j',B',H',R',I,I',_,_,D,C,
    outer,gm,inner,gp,_,_,_,_,_,_,yw,yw',_,_,_,ti,si,_⟩ := pair
  exact ⟨m,p,T,S,D,C,V,G,E',x,z,A,N,U,l,h,F,a,b,one,full,
    ⟨y,W,g,j,B,H,R,I,outer,gm,yw,ti⟩,y',W',g',j',B',H',R',I',inner,gp,yw',si⟩

#print axioms SpreadReport
#print axioms SpreadMix
#print axioms thermal_spread_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
