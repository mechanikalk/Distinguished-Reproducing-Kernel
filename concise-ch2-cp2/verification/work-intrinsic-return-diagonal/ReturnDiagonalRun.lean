import ReturnDiagonalEvaluate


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

variable {P : X → X → Prop} {L : X → X → X → Prop}

/-- Closure under any finite succession of full replies, including the input itself. -/
def dg_run (K L : X → X → X → Prop) :=
  ∀ R : (X → X → X → Prop) → Prop, R K →
    (∀ A B, R A → FullReply A B → R B) → R L

/-- A measured unit stays the same throughout every evaluation.
    The quantifiers do not provide the value of that unit. -/
def dg_uniform (K : X → X → X → Prop) (e : X) :=
  ∀ L, dg_run K L →
    (∀ x z, ReadS L x x z ↔ z=e) ∧
    (∀ x y, Links L x y → ∀ z, ReadQ L x y z ↔ z=e)

theorem dg_read (r : ReturnsAt K e f o) :
    (∀ x z, ReadS K x x z ↔ z=e) ∧
    (∀ x y, Links K x y → ∀ z, ReadQ K x y z ↔ z=e) := by
  obtain ⟨p,anc,ab,v⟩ := geometry r
  obtain ⟨q,s⟩ := read_both p anc ab true v
  exact ⟨fun x z => (s x x z).trans (dg_diagonal p anc x z),
    fun x y hit z => (q x y z).trans (dg_incident p anc hit z)⟩

/-- At every reachable table there is another reply with a fresh diagonal
    observation for each nonempty finite batch. -/
theorem dg_progress (w : WholeComparison K) (path : dg_run K L) :
    Agree K L ∧ WholeComparison L ∧ ∃ B, FullReply L B ∧ dg_run K B ∧ Expands L B := by
  have eq := path (Agree K) (fun _ _ _ => Iff.rfl) (fun _ _ h r x y z =>
    (h x y z).trans ((w.congr h).same r x y z))
  have cur := w.congr eq
  obtain ⟨B,b,g⟩ := one_reply.mp cur
  exact ⟨eq,cur,B,b,fun R base step => step L B (path R base step) b,g⟩

/-- The entire progression has exactly one measured unit. No condition
    on the existence of roots of all the recovered scalars is used. -/
theorem dg_uniform_iff (r : ReturnsAt K e f o) (a : X) : dg_uniform K a ↔ a=e := by
  constructor
  · intro h
    exact ((dg_read r).1 o a).mp (((h K (fun _ base _ => base)).1 o a).mpr rfl)
  intro h
  subst a
  intro L path
  obtain ⟨eq,w,_⟩ := dg_progress (datum_full r.datum) path
  obtain ⟨u,v,z,s⟩ := comparison_one.mp w
  have same := datum_functional s.datum o z e u ((eq o z e).mp (r.1.1 z)) (positive_column s o)
  exact same.symm ▸ dg_read s

#print axioms dg_run
#print axioms dg_uniform
#print axioms dg_read
#print axioms dg_progress
#print axioms dg_uniform_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
