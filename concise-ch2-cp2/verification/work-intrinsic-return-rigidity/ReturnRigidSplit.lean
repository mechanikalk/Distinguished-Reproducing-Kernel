import ReturnRigidOrigin
import ReturnRigidEqual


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

/-- The datum rules out only universal incidence beyond the four
    local tests. No distinguished pair is required to witness this. -/
def rr_datum (Q : X → X → Prop) :=
  (¬ ∀ x y, Q x y) ∧ ∃ e o, rb_constraints Q e o

/-- A successful local walk at the reference supplies a quiet point.
    Thus the diagonal test decides coincidence of the marks. -/
theorem rr_decide (h : rb_constraints Q e o) : e=o ∨ e≠o := by
  rcases h.2.2.1 e e (.inl rfl) (.inl rfl) with eq|eq|⟨_,_,_,_,S,_,_,_,_,_,w,hit,ret⟩
  · exact .inl eq
  · exact .inl eq
  obtain ⟨_,r,_⟩ := rb_trace w
  obtain ⟨f,_,q⟩ := sx_live (rb_shift_live h.1 h.2.1)
    ⟨S,sc_layer r,hit,fun x hx => ⟨x,ret x hx,fun _ => Iff.rfl⟩⟩
  exact .inr fun eq => q e (.inl rfl) (rr_equal h eq f e)

theorem rr_split (h : rb_constraints Q e o) :
    (e=o ∧ (∀ x y, Q x y) ∧ ∀ x, rb_still Q x) ∨
    (e≠o ∧ Origin Q o ∧ (∀ x, rb_still Q x ↔ x=o) ∧ (∀ x, ¬ Q x x) ∧
      ir_base Q e o ∧ sc_cycle Q e o) := by
  rcases rr_decide h with eq|neq
  · have full := rr_equal h eq
    exact .inl ⟨eq,full,fun _ _ _ _ _ _ _ => ⟨fun _ => full _ _,fun _ => full _ _⟩⟩
  obtain ⟨zero,fix⟩ := rr_origin h neq
  exact .inr ⟨neq,zero,fix,rb_no_loop h (rr_moves h neq),rr_previous h neq⟩

theorem rr_distinct (h : rb_constraints Q e o) :
    (¬ ∀ x y, Q x y) ↔ e≠o :=
  ⟨fun proper eq => proper (rr_equal h eq),
    fun neq full => (rr_origin h neq).1 e (full o e)⟩

/-- In particular a single missing comparison anywhere suffices,
    including a missing self-edge at an unspecified point. -/
theorem rr_tests (h : rb_constraints Q e o) :
    ((¬ ∀ x y, Q x y) ↔ ∃ x y, ¬ Q x y) ∧
    ((¬ ∀ x y, Q x y) ↔ ∃ x, ¬ Q x x) ∧
    ((¬ ∀ x y, Q x y) ↔ ∀ x, ¬ Q x x) ∧
    ((¬ ∀ x y, Q x y) ↔ ¬ ∀ x, rb_still Q x) ∧
    ((¬ ∀ x y, Q x y) ↔ Origin Q o) := by
  have clean := fun p => rb_no_loop h (rr_moves h ((rr_distinct h).mp p))
  have moved : (¬ ∀ x y, Q x y) ↔ ¬ ∀ x, rb_still Q x :=
    ⟨fun p => rr_moves h ((rr_distinct h).mp p),
      fun m full => rb_no_loop h m e (full e e)⟩
  refine ⟨⟨fun p => ⟨e,e,clean p e⟩,?_⟩,⟨fun p => ⟨e,clean p e⟩,?_⟩,
    ⟨clean,fun no full => no e (full e e)⟩,moved,moved.trans (rb_tests h).2.1⟩
  · rintro ⟨x,y,no⟩ full
    exact no (full x y)
  rintro ⟨x,no⟩ full
  exact no (full x x)

theorem rr_equiv : rr_datum Q ↔ ir_datum Q := by
  constructor
  · rintro ⟨p,e,o,h⟩
    exact ⟨e,o,rr_previous h ((rr_distinct h).mp p)⟩
  rintro ⟨e,o,g,c⟩
  obtain ⟨h,neq⟩ := rr_marked.mpr ⟨g,c⟩
  exact ⟨(rr_distinct h).mpr neq,e,o,h⟩

theorem rr_classify : (∃ e o, rb_constraints Q e o) ↔
    ((∃ _e : X, ∀ x y, Q x y) ∨ ir_datum Q) := by
  constructor
  · rintro ⟨e,o,h⟩
    rcases rr_decide h with eq|neq
    · exact .inl ⟨e,rr_equal h eq⟩
    exact .inr ⟨e,o,rr_previous h neq⟩
  rintro (⟨e,full⟩|r)
  · exact ⟨e,e,rr_full full e⟩
  exact (rr_equiv.mpr r).2

#print axioms rr_datum
#print axioms rr_decide
#print axioms rr_split
#print axioms rr_distinct
#print axioms rr_tests
#print axioms rr_equiv
#print axioms rr_classify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
