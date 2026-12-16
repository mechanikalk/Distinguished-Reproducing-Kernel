import NativeStateSymmetrySketchWeak

/-! For an inhabited pivot row the equivalent tests also recover motions transporting actual common neighbors. The equivalence itself uses only the disjointness test. -/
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


structure Sketch (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  edge : ∃ x, Q e x
  reverse : ∀ {a x}, Radial Q e a → Q a x → Q x a
  axis : DistinctAxis Q e
  detect : Detects Q e f
  exchange : ExchangeAxes Q e f
  orbits : Homogeneous Q e
  slide : ∃ M, Slide Q f M ∧ M o e
  read : ∀ x, ∃ a, Radial Q e a ∧ Same Q e a x
  move : WeakPivotMoves Q e o

theorem Sketch.unit (d : Sketch Q e f o) : ¬ Origin Q e := by
  obtain ⟨x,h⟩ := d.edge
  exact fun z => z x h

theorem Sketch.weak (d : Sketch Q e f o) : WeakSketch Q e f o :=
  ⟨d.origin,d.unit,d.reverse,d.axis,d.detect,d.exchange,d.orbits,d.slide,d.read,d.move⟩

theorem Sketch.spine (d : Sketch Q e f o) : Spine Q e f o := d.weak.spine

theorem sketch_iff : Sketch Q e f o ↔ Spine Q e f o ∧ ∃ x, Q e x :=
  ⟨fun d => ⟨d.spine,d.edge⟩,fun ⟨p,edge⟩ => ⟨p.origin,edge,p.reverse,fun r => p.axis r,
    detects_spine p,p.exchange,p.orbits,p.axis_slide (.inl rfl),p.read,weak_pivot p⟩⟩

def PivotMoves (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → ¬ Origin Q a →
    ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e a ∧
      ∀ x y, M x y → (CommonNeighbor Q e x ↔ CommonNeighbor Q a y)

theorem Sketch.pivot_moves (d : Sketch Q e f o) : PivotMoves Q e o := by
  intro a ra na
  obtain ⟨M,N,m,n,mo,_,ma,hit⟩ := scale_pair d.spine d.edge ra na
  refine ⟨M,m,mo,ma,?_⟩
  intro x y mx
  constructor
  · rintro ⟨t,l,r⟩
    obtain ⟨v,nt⟩ := n.total t
    exact ⟨v,(hit _ _ _ _ ma nt).mp l,(hit _ _ _ _ mx nt).mp r⟩
  · rintro ⟨t,l,r⟩
    obtain ⟨v,nt⟩ := n.onto t
    exact ⟨v,(hit _ _ _ _ ma nt).mpr l,(hit _ _ _ _ mx nt).mpr r⟩

#print axioms Sketch
#print axioms Sketch.unit
#print axioms Sketch.weak
#print axioms Sketch.spine
#print axioms sketch_iff
#print axioms PivotMoves
#print axioms Sketch.pivot_moves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
