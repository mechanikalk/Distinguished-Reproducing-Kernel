import NativeRelationalFrameNames

/-! The response witnesses a slide. Its final step and the reference section generate access to every radial point, even before proving the orbit identity. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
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

theorem leg_slide (h : Leg K e f o x y t) : ∃ M, Slide (KernelEdges K) f M ∧ M o e := by
  obtain ⟨_,_,⟨_,⟨_,_,_,_,M,m,s,_⟩,_⟩,_⟩ := h
  exact ⟨M,m,s⟩

theorem walk_slide (h : Walk K e f o x y z) :
    ∃ M, Slide (KernelEdges K) f M ∧ M o e := by
  obtain ⟨_,_,_,_,_,_,_,l,_⟩ := h
  exact leg_slide l

theorem reached_move (h : Reached K e f o x z t) : x=o ∨ Seen K e o x := by
  obtain ⟨_,_,_,⟨_,⟨_,m⟩,_⟩,_⟩ := h
  exact m.imp And.left (fun ⟨_,_,j,u,_⟩ => ⟨_,_,j,u⟩)

variable (d : Generates K e f o)
include d

theorem Generates.returned : Agree K (Walk K e f o) := d.2.2.2.2.2.2.2

theorem Generates.origin : Origin (KernelEdges K) o := d.1.origin

theorem Generates.symm (x y : X) : KernelEdges K x y → KernelEdges K y x :=
  d.1.symm d.2.1 x y

theorem Generates.edge : ∃ x, KernelEdges K e x := by
  obtain ⟨x,v⟩ := d.2.1.1
  exact ⟨x,d.symm _ _ ((d.1.edges x e).mpr v)⟩

theorem Generates.unit : ¬ Origin (KernelEdges K) e :=
  fun h => d.edge.elim fun x v => h x v

theorem Generates.exchange : ExchangeAxes (KernelEdges K) e f := d.2.2.2.2.2.1

theorem Generates.upright : ¬ Origin (KernelEdges K) f := by
  obtain ⟨_,j,h,_⟩ := d.exchange
  exact fun z => d.unit ((j.origin h).mpr z)

theorem Generates.slide : ∃ M, Slide (KernelEdges K) f M ∧ M o e :=
  walk_slide ((d.returned _ _ _).mp (d.1.1 e))

theorem Generates.transverse : Same (KernelEdges K) f o e := by
  obtain ⟨_,m,h⟩ := d.slide
  exact m.along h

theorem Generates.column (x : X) : ∃ a, Test K e o x e a ∧ (a=o ∨ Seen K e o a) := by
  obtain ⟨_,h⟩ := d.2.2.1 x
  obtain ⟨_,_,j,r,_⟩ := (d.returned _ _ _).mp h
  exact ⟨_,j,reached_move r⟩

theorem Generates.access (ra : Radial (KernelEdges K) e a) : a=o ∨ Seen K e o a := by
  obtain ⟨_,j,h⟩ := d.column a
  exact (reads_self d.2.2.2.1 ra j).symm ▸ h

theorem Generates.read (x : X) : ∃ a, Radial (KernelEdges K) e a ∧ Same (KernelEdges K) e a x := by
  obtain ⟨a,t,_⟩ := d.column x
  refine ⟨a,t.1,?_⟩
  intro u ru
  rcases d.access ru with rfl|v
  · exact ⟨fun g => (d.origin _ (d.symm _ _ g)).elim,fun g => (d.origin _ (d.symm _ _ g)).elim⟩
  · exact (reads_unit t v).symm

#print axioms leg_slide
#print axioms walk_slide
#print axioms reached_move
#print axioms Generates.returned
#print axioms Generates.origin
#print axioms Generates.symm
#print axioms Generates.edge
#print axioms Generates.unit
#print axioms Generates.exchange
#print axioms Generates.upright
#print axioms Generates.slide
#print axioms Generates.transverse
#print axioms Generates.column
#print axioms Generates.access
#print axioms Generates.read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
