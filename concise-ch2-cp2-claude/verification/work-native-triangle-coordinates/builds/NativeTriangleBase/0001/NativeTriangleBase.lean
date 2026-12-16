import NativeAxialSelectionDual

/-! Cartesian coordinates relative to an axial quarter turn. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


structure Cartesian (Q : X → X → Prop) (e f i x a b : X) : Prop where
  realPart : Adjoint Q e f a a
  imagPart : Adjoint Q e f b b
  value : ∃ u, Times Q e f i b u ∧ Plus Q e f a u x

theorem Cartesian.radial (d : Cartesian Q e f i x a b) : Radial Q e x := by
  obtain ⟨_,_,s⟩ := d.value
  exact s.1

theorem Cartesian.single (p : Spine Q e f o) (d : Cartesian Q e f i x a b)
    (g : Cartesian Q e f i y a b) : x=y := by
  obtain ⟨_,m,s⟩ := d.value
  obtain ⟨_,n,t⟩ := g.value
  exact p.incidence.single p.moves s (p.incidence.rays.single n m ▸ t)

#print axioms Cartesian
#print axioms Cartesian.radial
#print axioms Cartesian.single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
