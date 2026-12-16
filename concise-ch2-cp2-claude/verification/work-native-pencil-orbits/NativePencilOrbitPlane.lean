import NativePencilOrbitGrid
import NativePencilOrbitFour
import NativePencilOrbitConverse

/-! The local hypotheses give all geometric inputs except normalization of the mark and transposition of the probe table. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem Spine.frame : Generation.Frame Q e f := by
  obtain ⟨_,d,ef,_,fix⟩ := p.exchange
  exact ⟨⟨_,p.origin⟩,⟨f,p.upright,fun _ r h => p.origin _ ((p.high _ r).mpr h)⟩,
    p.projection,p.cover,fun h => p.detect h,fun r => p.axis r,
    fun r => p.reverse r,_,d,ef,fix⟩

theorem Spine.sweep : Sweep Q e := fun x _ => p.orbits.transitive x

theorem Spine.moves : Movements Q e :=
  p.frame.movements_of_orbit p.sweep p.slides p.four p.scale

theorem Spine.incidence : Seed.Incidence Q e f := p.frame.incidence p.moves p.sweep

theorem Spine.planar (a : Anchor Q e) (t : Transpose Q e f) : Planar Q e f :=
  planar_iff.mpr (p.frame.plane p.moves (mirror_of_transpose p.frame p.moves p.sweep a t)
    p.thin p.sweep)

omit p in
theorem pencil_iff : Planar Q e f ↔ (∃ o, Spine Q e f o) ∧ Anchor Q e ∧ Transpose Q e f := by
  constructor
  · intro h
    obtain ⟨_,ho⟩ := h.frame.origin
    exact ⟨⟨_,spine_of_planar h ho⟩,h.anchor,h.transpose⟩
  · rintro ⟨⟨_,s⟩,a,t⟩
    exact s.planar a t

#print axioms Spine.frame
#print axioms Spine.sweep
#print axioms Spine.moves
#print axioms Spine.incidence
#print axioms Spine.planar
#print axioms pencil_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
