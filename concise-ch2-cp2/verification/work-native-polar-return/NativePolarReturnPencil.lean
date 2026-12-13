import NativePolarReturnPencilCross

/-! Axial rescalings alone force the pencil test when combined with the other incidence and motion constraints. -/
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

variable (d : PencilSketch Q e f o)
include d

theorem PencilSketch.pencil (ra : Radial Q e a) (na : ¬ Origin Q a) (x : X) :
    Radial Q a x ↔ Radial Q e x := by
  refine ⟨?_,d.inclusion ra na⟩
  rintro (rfl|no)
  · exact ra
  apply (d.low x).mpr
  intro k rk
  refine ⟨fun h => (d.origin k h).elim,fun hit => ?_⟩
  have nx : ¬ Radial Q e x := fun r => d.origin k ((d.bottom r k rk).mpr hit)
  obtain ⟨_,cross,eq⟩ := d.oblique nx
  apply False.elim
  apply na
  intro t h
  obtain ⟨u,l,r⟩ := cross t k
  exact no ⟨u,d.symm _ _ ((l a ra).mp (d.symm _ _ h)),(eq _ _ r).mpr hit⟩

theorem PencilSketch.orbit : PencilOrbit Q e o := by
  intro x
  obtain ⟨a,ra,s⟩ := d.read x
  rcases d.split ra with rfl|na
  · exact .inl s
  obtain ⟨_,m,mo,ma⟩ := d.move a ra na
  exact .inr ⟨_,_,m,mo,ma,s⟩

theorem PencilSketch.spine : Spine Q e f o :=
  (show LocalSpine Q e f o from ⟨d.origin,fun z => d.pin z,d.unit,d.low,d.pencil,
    d.reverse,d.exchange,d.orbits,d.slide,d.orbit⟩).spine

theorem PencilSketch.pivot : WeakPivotMoves Q e o := weak_pivot d.spine

omit d in
theorem pencil_sketch_iff : PencilSketch Q e f o ↔ Spine Q e f o :=
  ⟨PencilSketch.spine,fun p => ⟨p.origin,p.unit,p.reverse,fun r => p.axis r,detects_spine p,
    p.exchange,p.orbits,p.axis_slide (.inl rfl),p.read,fun _ r n => p.normalize r n⟩⟩

#print axioms PencilSketch.pencil
#print axioms PencilSketch.orbit
#print axioms PencilSketch.spine
#print axioms PencilSketch.pivot
#print axioms pencil_sketch_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
