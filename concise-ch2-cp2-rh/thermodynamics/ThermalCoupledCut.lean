import ThermalCoupledModes
import ThermalEntropyCut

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

/-- Every interval on the combined diagonal splits at the two
    actual measurements. All sums of their intervals occur, even
    if the original subdivision did not contain that cut. -/
theorem thermal_coupled_cut (w : rw_marked Q e o f M D P)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V) :
    ∃ x W i j B H R y z k l C I J,
      ModeGeometry Q e o K L r s T x W i j B H R ∧ SameRow Q i m ∧
      ModeGeometry Q e o K L r s S y z k l C I J ∧ SameRow Q k p ∧
      IntrinsicSum Q B C A ∧ am_mul Q e o R J N ∧
      ∀ u v, EntropyBand Q e o A N u v ↔
        ∃ x₁ x₂ y₁ y₂, EntropyBand Q e o B R x₁ x₂ ∧ EntropyBand Q e o C J y₁ y₂ ∧
          IntrinsicSum Q x₁ y₁ u ∧ IntrinsicSum Q x₂ y₂ v := by
  obtain ⟨x,W,i,j,B,H,R,y,z,k,l,C,I,J,_,_,_,_,_,_,outer,im,inner,kp,_,_,_,_,bc,rj,_⟩ := pair
  obtain ⟨_,_,_,_,_,_,_,_,fr,_⟩ := thermal_geometry_read w outer
  obtain ⟨_,_,_,_,_,_,_,_,fj,_⟩ := thermal_geometry_read w inner
  exact ⟨x,W,i,j,B,H,R,y,z,k,l,C,I,J,outer,im,inner,kp,bc,rj,
    fun _ _ => thermal_entropy_cut w (an_swap w bc) rj fr fj⟩

#print axioms thermal_coupled_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
