import ThermalEnergyPrecision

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

/-- The first positive observation on the closed solution checks
    the unit gain and both measured deficits simultaneously. -/
theorem thermal_energy_precision_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s k u G₁ G₂ : X), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
    IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
    IntrinsicSum Q e u o ∧ am_mul Q e o s G₁ u ∧ am_mul Q e o r G₂ u ∧
    ∃ E' x z m p T S A N U V l h,
    RetainedObservation Q e o K L r s k e E' x z m p T S A N U V l h ∧
    rc_count Q e o m ∧ RadialLe Q e o e m ∧ am_mul Q e o m p e ∧
    ∃ a Z₁ Z₂ D C A₁ A₂ B₁ B₂ C₁ C₂,
      rc_count Q e o a ∧ am_mul Q e o a T m ∧ am_mul Q e o a S e ∧
      ShellTotal Q e o K L a m G₁ G₂ Z₁ ∧ ShellTotal Q e o K L a e G₁ G₂ Z₂ ∧
      ro_positive Q e o Z₁ ∧ ro_positive Q e o Z₂ ∧ IntrinsicSum Q D C V ∧
      (∃ y b c d F H R I, ModeGeometry Q e o K L r s T y b c d F H R ∧
        SameRow Q c m ∧ IntrinsicSum Q y b I ∧ am_mul Q e o T I D) ∧
      (∃ y b c d F H R I, ModeGeometry Q e o K L r s S y b c d F H R ∧
        SameRow Q c p ∧ IntrinsicSum Q y b I ∧ am_mul Q e o S I C) ∧
      ro_positive Q e o D ∧ ro_less Q e o D m ∧ ro_positive Q e o C ∧ ro_less Q e o C p ∧
      am_mul Q e o r D A₁ ∧ am_mul Q e o s Z₁ B₁ ∧ am_mul Q e o r m C₁ ∧
      IntrinsicSum Q A₁ B₁ C₁ ∧ ro_less Q e o m A₁ ∧
      am_mul Q e o r C A₂ ∧ am_mul Q e o s Z₂ B₂ ∧ am_mul Q e o r p C₂ ∧
      IntrinsicSum Q A₂ B₂ C₂ ∧ ro_less Q e o p A₂ ∧
      ∃ y, am_mul Q e o e C y ∧ ro_positive Q e o y ∧ ro_less Q e o y e := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_energy_precision (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,k,u,G₁,G₂,two,three,five,eu,sg,rw,ce,ne,le,all⟩ := part
  obtain ⟨⟨E',x,z,m,p,T,S,A,N,U,V,l,h,one⟩,ready⟩ := all e ce ne e ce le
  exact ⟨X,Q,e,o,K,L,r,s,k,u,G₁,G₂,ee,origin,solution,two,three,five,eu,sg,rw,
    E',x,z,m,p,T,S,A,N,U,V,l,h,one,ready E' x z m p T S A N U V l h one⟩

#print axioms thermal_energy_precision_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
