import NativeAxialSelectionTriangle

/-! The two observations classify precisely the orbits of all measurement transports fixing the unit. A single reflection witnesses simultaneous exchange of conjugates across the whole axis. -/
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
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def MarkOrbit (A : X → X → X → Prop) (e x y : X) :=
  ∃ D, Transport A D ∧ D e e ∧ D x y

theorem marks_orbit (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (w : MarkOrbit A e x y) : TwoMarks A e o x y := by
  obtain ⟨_,t,u,r⟩ := w
  obtain ⟨_,a⟩ := (graph_local h vA).1 o x
  obtain ⟨_,b⟩ := (graph_local h vA).1 x e
  exact ⟨⟨_,a,(t.2.2 (h.spine.bridge_pin (reading_bridge h vA t)) r _).mp a⟩,
    _,b,(t.2.2 r u _).mp b⟩

theorem axial_reflection (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (c : Abelian Q e f) : Transport A (Twin Q e f) := by
  have p := h.spine
  apply reversed_to_reading h vA c
  refine ⟨twin_total p,?_,fun u w => twin_form_flip p c u w true⟩
  intro x
  obtain ⟨_,g⟩ := twin_total p x
  exact ⟨_,g.reverse p⟩

theorem adjoint_motion (p : Spine Q e f o) (a : Adjoint Q e f x y) : Twin Q e f x y :=
  ⟨x,o,y,o,p.row_zero a.radial,p.row_zero a.1,a,adjoint_zero p⟩

theorem axial_orbits (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (c : Abelian Q e f) (rx : Radial Q e x) (ry : Radial Q e y) :
    MarkOrbit A e x y ↔ TwoMarks A e o x y := by
  refine ⟨marks_orbit h vA,fun k => ?_⟩
  rcases (marks_adjoint h vA c rx ry).mp k with rfl|a
  · exact ⟨Eq,(marked_symmetry h vA Eq).mpr
      ⟨bridge_identity Q,fun t _ => t ▸ Iff.rfl⟩,rfl,rfl⟩
  exact ⟨_,axial_reflection h vA c,twin_pivot h.spine,adjoint_motion h.spine a⟩

#print axioms MarkOrbit
#print axioms marks_orbit
#print axioms axial_reflection
#print axioms adjoint_motion
#print axioms axial_orbits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
