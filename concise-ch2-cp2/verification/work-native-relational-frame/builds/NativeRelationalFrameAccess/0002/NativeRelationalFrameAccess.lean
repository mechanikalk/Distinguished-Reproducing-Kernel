import NativeRelationalFrameNames

/-! Only the constructed column and constant row are needed to generate the radial actions. The original table may be incomplete. -/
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

def Trace (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  (Origin Q o ∧ ¬ Origin Q e) ∧ (∀ x y, Q x y → Q y x) ∧
  Section (Walk K e f o) e ∧ Recognizes K e o ∧ Detects Q e f ∧
  ExchangeAxes Q e f ∧ Homogeneous Q e ∧ (∀ z, ConstantRow (Walk K e f o) o z ↔ z=e)

theorem Generates.returned (d : Generates K e f o) : Agree K (Walk K e f o) := d.2.2.2.2.2.2.2

theorem Generates.edge (d : Generates K e f o) : ∃ x, KernelEdges K e x := by
  obtain ⟨x,v⟩ := d.2.1.1
  exact ⟨x,d.1.symm d.2.1 _ _ ((d.1.edges x e).mpr v)⟩

theorem Generates.trace (d : Generates K e f o) : Trace K e f o := by
  obtain ⟨x,h⟩ := d.edge
  refine ⟨⟨d.1.origin,fun n => n x h⟩,d.1.symm d.2.1,?_,d.2.2.2.1,d.2.2.2.2.1,
    d.2.2.2.2.2.1,d.2.2.2.2.2.2.1,?_⟩
  · intro a
    obtain ⟨_,k⟩ := d.2.2.1 a
    exact ⟨_,(d.returned _ _ _).mp k⟩
  · intro z
    exact ⟨fun r => (d.1.2.1 o z (fun y => (d.returned _ _ _).mpr (r y))).2,
      fun eq y => (d.returned _ _ _).mp (eq.symm ▸ d.1.1 y)⟩

variable (d : Trace K e f o)
include d

theorem Trace.origin : Origin (KernelEdges K) o := d.1.1

theorem Trace.symm (x y : X) : KernelEdges K x y → KernelEdges K y x := d.2.1 x y

theorem Trace.unit : ¬ Origin (KernelEdges K) e := d.1.2

theorem Trace.constant (z : X) : ConstantRow (Walk K e f o) o z ↔ z=e := d.2.2.2.2.2.2.2 z

theorem Trace.pin (s : SameRow (KernelEdges K) e b) : b=e :=
  (d.constant b).mp (fun y => walk_rows ((d.constant e).mpr rfl y) s)

theorem Trace.exchange : ExchangeAxes (KernelEdges K) e f := d.2.2.2.2.2.1

theorem Trace.upright : ¬ Origin (KernelEdges K) f := by
  obtain ⟨_,j,h,_⟩ := d.exchange
  exact fun z => d.unit ((j.origin h).mpr z)

theorem Trace.slide : ∃ M, Slide (KernelEdges K) f M ∧ M o e :=
  walk_slide ((d.constant e).mpr rfl e)

theorem Trace.transverse : Same (KernelEdges K) f o e := by
  obtain ⟨_,m,h⟩ := d.slide
  exact m.along h

theorem Trace.column (x : X) : ∃ a, Test K e o x e a ∧ (a=o ∨ Seen K e o a) := by
  obtain ⟨_,h⟩ := d.2.2.1 x
  obtain ⟨_,_,j,r,_⟩ := h
  exact ⟨_,j,reached_move r⟩

theorem Trace.access (ra : Radial (KernelEdges K) e a) : a=o ∨ Seen K e o a := by
  obtain ⟨_,j,h⟩ := d.column a
  exact (reads_self d.2.2.2.1 ra j).symm ▸ h

theorem Trace.read (x : X) : ∃ a, Radial (KernelEdges K) e a ∧ Same (KernelEdges K) e a x := by
  obtain ⟨a,t,_⟩ := d.column x
  refine ⟨a,t.1,?_⟩
  intro u ru
  rcases d.access ru with rfl|v
  · exact ⟨fun g => (d.origin _ (d.symm _ _ g)).elim,fun g => (d.origin _ (d.symm _ _ g)).elim⟩
  · exact (reads_unit t v).symm

#print axioms leg_slide
#print axioms walk_slide
#print axioms reached_move
#print axioms Trace
#print axioms Generates.returned
#print axioms Generates.edge
#print axioms Generates.trace
#print axioms Trace.origin
#print axioms Trace.symm
#print axioms Trace.unit
#print axioms Trace.constant
#print axioms Trace.pin
#print axioms Trace.exchange
#print axioms Trace.upright
#print axioms Trace.slide
#print axioms Trace.transverse
#print axioms Trace.column
#print axioms Trace.access
#print axioms Trace.read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
