import ReturnResidualPath


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {P T : X → X → Prop}

/-- Agreement at any live input suffices. Align it by an incidence
    bridge, then precompose with a paired motion out of e. -/
theorem rs_faithful (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (m : sc_pair Q M N) (p : sc_pair Q P T) (nx : ¬ Origin Q x)
    (xa : M x a) (xb : P x b) (row : SameRow Q a b)
    (yu : M y u) (yv : P y v) : SameRow Q u v := by
  obtain ⟨w,D,d,xw,al⟩ := rot x
  have neq : e≠o := fun eq => ne (eq.symm ▸ zero)
  obtain ⟨U,V,h,ew⟩ := (ct_partner loc (ct_aligned neq loc al)).resolve_left
    (fun eq => nx ((d.origin xw).mpr (eq.symm ▸ zero)))
  obtain ⟨a',aa⟩ := d.left a
  obtain ⟨b',bb⟩ := d.left b
  obtain ⟨y',yy⟩ := d.left y
  obtain ⟨u',uu⟩ := d.left u
  obtain ⟨v',vv⟩ := d.left v
  obtain ⟨k,ky⟩ := h.1.2.1 y'
  exact (ir_push_row d uu vv).mpr (ct_faithful sym ne neq loc
    (sc_join h (ir_pair d m)) (sc_join h (ir_pair d p))
    ⟨w,ew,x,a,xw,aa,xa⟩ ⟨w,ew,x,b,xw,bb,xb⟩ ((ir_push_row d aa bb).mp row)
    (x:=k) ⟨y',ky,y,u,yy,uu,yu⟩ ⟨y',ky,y,v,yy,vv,yv⟩)

/-- A single edge survives the two orders. Neither endpoint is marked. -/
def rs_edge (Q M N D : X → X → Prop) :=
  ∃ x y z w, Q x y ∧ Chain M D x z ∧ Chain D N y w ∧ Q z w

/-- Only common motions are tested against each other. -/
def rs_test (Q : X → X → Prop) :=
  ∀ M D, sc_pair Q M M → sc_pair Q D D → rs_edge Q M M D

#print axioms rs_faithful
#print axioms rs_edge
#print axioms rs_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
