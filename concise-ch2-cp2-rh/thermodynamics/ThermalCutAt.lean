import ThermalCutFactor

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

/-- A cut at specified endpoints. The factors are recovered from the
    endpoints. The weights, masses and separating amplitude all refer
    to these exact three measurements. -/
def CutAt (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b Z U G W x y z w₁ w₂ m₁ m₂ p : X) : Prop :=
  ∃ u v, ¬ SameRow Q u o ∧ ¬ SameRow Q v o ∧
    CutReadings Q e o K L a b Z U G W x y z u v w₁ w₂ m₁ m₂ p

/-- Move both intervening steps to the specified points. The amplitude
    at the common point and the cumulative differences stay the same. -/
theorem thermal_cut_at (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xd : K x x d) (yi : K y y i) (zj : K z z j)
    (nu : ¬ SameRow Q u o) (nv : ¬ SameRow Q v o)
    (uc : K u u c) (vh : K v v h)
    (dc : am_mul Q e o d c i) (ih : am_mul Q e o i h j)
    (cut : MeasuredCut Q e o K L a b Z U G W x u v A B C E p) :
    CutAt Q e o K L a b Z U G W x y z A B C E p := by
  obtain ⟨y',z',i₀,i₁,i₂,q₀,q₁,q₂,R₀,S₀,V₀,R₁,S₁,V₁,R₂,S₂,V₂,p₁,
    start,mid,stop,amp,pa,⟨d',c',i',h',j',kx,ku,ky,kv,kz,dc',ih'⟩,read⟩ := cut
  have ie := thermal_factor_label w k' kx ku dc' xd uc dc
  have je := am_congr w ih' ih ie ((compact_entries w k').2.1 _ _ _ _ kv vh)
  exact ⟨u,v,nu,nv,i₀,i₁,i₂,q₀,q₁,q₂,R₀,S₀,V₀,R₁,S₁,V₁,R₂,S₂,V₂,p₁,start,
    thermal_step_at_diagonal w k' l' ky yi ie mid,thermal_step_at_diagonal w k' l' kz zj je stop,
    thermal_amplitude_at_diagonal w k' ky yi ie amp,pa,⟨d,c,i,h,j,xd,uc,yi,vh,zj,dc,ih⟩,read⟩

#print axioms CutAt
#print axioms thermal_cut_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
