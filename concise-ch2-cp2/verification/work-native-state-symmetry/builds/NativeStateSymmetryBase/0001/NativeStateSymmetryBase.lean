import NativeUnitSelectionArithmetic

/-! Relabelling the whole state through an incidence correspondence, with no action supplied on its output labels. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Carries (D : X → X → Prop) (K L : X → X → X → Prop) :=
  ∀ {x y z u v w}, D x u → D y v → D z w → (K x y z ↔ L u v w)

def RigidMap (D : X → X → Prop) :=
  (∀ {x y z}, D x y → D x z → y=z) ∧ (∀ {x y z}, D y x → D z x → y=z)

theorem RigidMap.reverse (r : RigidMap D) : RigidMap (Reverse D) := ⟨r.2,r.1⟩

theorem Carries.reverse (h : Carries D K L) : Carries (Reverse D) L K :=
  fun u v w => (h u v w).symm

#print axioms Carries
#print axioms RigidMap
#print axioms RigidMap.reverse
#print axioms Carries.reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
