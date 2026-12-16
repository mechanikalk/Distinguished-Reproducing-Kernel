import ReturnInteriorEscape
import ReturnInteriorShrink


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


variable {L : X → X → X → Prop}
variable {s n g : X}

/-- An output shared by both directions of a cell, below the unit.
    Its comparison with the unit only has to recur on a pair of
    opposite outputs whose first member is not strictly exterior. -/
def it_read (K : X → X → X → Prop) (e : X) :=
  ∀ x d, K x e d → K e x d → Range.Precedes K d e → ¬ Range.Precedes K e d →
    ∃ a h s t u, K a h s ∧ K h a t ∧ K s t u ∧ K d e u ∧
      ¬ (Range.Precedes K e s ∧ ¬ Range.Precedes K s e)

theorem it_read_iff (r : ReturnsAt K e f o) :
    it_read K e ↔ cl_full K := by
  constructor
  · intro read
    apply it_shrink r
    rintro d fd ⟨x,xe⟩ inside
    obtain ⟨p,_,_,ag⟩ := geometry r
    have ex := (ag _ _ _).mpr (reverse_compact p ((ag _ _ _).mp xe) fd)
    obtain ⟨le,lt⟩ := (fi_raw r d).mp inside
    obtain ⟨a,h,s,t,u,ah,ha,st,de,safe⟩ := read x d xe ex le lt
    exact ⟨s,it_escape r fd inside ah ha st de (fun out => safe ((fi_out r s).mp out))⟩
  intro full x d xe _ le lt
  obtain ⟨a,s,t,ae,ea,sq⟩ := pp_root r (cl_history r full) xe
  obtain ⟨u,st,de⟩ := pp_square r ae ea sq
  exact ⟨a,e,s,t,u,ae,ea,st,de,fun out =>
    it_safe r ((fi_open r sq).mp ((fi_raw r d).mpr ⟨le,lt⟩)) ((fi_out r s).mpr out)⟩

/-- Reproduce one cell within its old common bound. There is no
    named reference, external order or specified next state. -/
def it_copy (K : X → X → X → Prop) :=
  ∀ x y z w u v b, K x y u → K z w v → Range.Precedes K u b → Range.Precedes K v b →
    ∃ a h s t c, K a h s ∧ K h a t ∧ K s t c ∧ K u v c ∧ Range.Precedes K s b

theorem it_at_unit (r : ReturnsAt K e f o) (h : it_copy K) : it_read K e := by
  intro x d xe _ le _
  obtain ⟨a,b,s,t,u,ab,ba,st,de,se⟩ := h x e o o d e e xe (r.1.1 o) le (Range.reflexive r e)
  exact ⟨a,b,s,t,u,ab,ba,st,de,fun bad => bad.2 se⟩

#print axioms it_read
#print axioms it_read_iff
#print axioms it_copy
#print axioms it_at_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
