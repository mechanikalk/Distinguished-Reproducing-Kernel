import ThermalPairChannels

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

/-- Record two measured mode pairs together. Multiply their form
    diagonals and add their radius and energy readings. This definition
    contains no contact, extremality, change, or entropy condition. -/
def CoupledModes (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (r s m p T S F G a b A N U V : X) : Prop :=
  ∃ x W i j B H R y z k l C I J E Y U₁ U₂ L₁ L₂,
    ModeGeometry Q e o K L r s T x W i j B H R ∧ SameRow Q i m ∧
    ModeGeometry Q e o K L r s S y z k l C I J ∧ SameRow Q k p ∧
    am_mul Q e o x y F ∧ am_mul Q e o W z G ∧
    IntrinsicSum Q i k a ∧ IntrinsicSum Q j l b ∧
    IntrinsicSum Q B C A ∧ am_mul Q e o R J N ∧
    IntrinsicSum Q x W E ∧ IntrinsicSum Q y z Y ∧
    am_mul Q e o T B U₁ ∧ am_mul Q e o S C U₂ ∧ IntrinsicSum Q U₁ U₂ U ∧
    am_mul Q e o T E L₁ ∧ am_mul Q e o S Y L₂ ∧ IntrinsicSum Q L₁ L₂ V

/-- No compatibility of the two observations is needed to take
    their joint reading. -/
theorem thermal_coupled_exists (w : rw_marked Q e o f M D P)
    (outer : ModeGeometry Q e o K L r s T x W i j B H R) (im : SameRow Q i m)
    (inner : ModeGeometry Q e o K L r s S y z k l C I J) (kp : SameRow Q k p)
    (pt : ro_positive Q e o T) (ps : ro_positive Q e o S) :
    ∃ F G a b A N U V, CoupledModes Q e o K L r s m p T S F G a b A N U V := by
  obtain ⟨_,_,_,_,wx,_,pw,pr,_⟩ := thermal_geometry_read w outer
  obtain ⟨F,xy,_⟩ := am_total w (ad_axis w wx) y
  obtain ⟨G,wz,_⟩ := am_total w (am_star_axis w (ro_self w pw.1)) z
  obtain ⟨N,rj,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) J
  obtain ⟨a,ik⟩ := (an_group w).reversible.toProbeSum.total i k
  obtain ⟨b,jl⟩ := (an_group w).reversible.toProbeSum.total j l
  obtain ⟨A,bc⟩ := (an_group w).reversible.toProbeSum.total B C
  obtain ⟨E,xw⟩ := (an_group w).reversible.toProbeSum.total x W
  obtain ⟨Y,yz⟩ := (an_group w).reversible.toProbeSum.total y z
  obtain ⟨U₁,tb,_⟩ := am_total w (am_star_axis w (ro_self w pt.1)) B
  obtain ⟨U₂,sc,_⟩ := am_total w (am_star_axis w (ro_self w ps.1)) C
  obtain ⟨L₁,te,_⟩ := am_total w (ad_axis w tb) E
  obtain ⟨L₂,sy,_⟩ := am_total w (ad_axis w sc) Y
  obtain ⟨U,us⟩ := (an_group w).reversible.toProbeSum.total U₁ U₂
  obtain ⟨V,ls⟩ := (an_group w).reversible.toProbeSum.total L₁ L₂
  exact ⟨F,G,a,b,A,N,U,V,x,W,i,j,B,H,R,y,z,k,l,C,I,J,E,Y,U₁,U₂,L₁,L₂,
    outer,im,inner,kp,xy,wz,ik,jl,bc,rj,xw,yz,tb,sc,us,te,sy,ls⟩

#print axioms CoupledModes
#print axioms thermal_coupled_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
