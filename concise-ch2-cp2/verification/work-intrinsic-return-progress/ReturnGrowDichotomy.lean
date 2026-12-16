import ReturnGrowOrient
import ReturnGrowIntersection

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


/-- The quiet axis and the paired motions decide whether the original
    displacement stops somewhere on the reference axis or carries
    a transverse contact. There is no crossed comparison in this proof. -/
theorem gr_step_or (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    (∃ x, Radial Q e x ∧ M x x) ∨ tr_step Q e o M := by
  have zero := ex_origin sym step loc.1 (fun _ r => ct_partner loc r) turn
  have ne := ex_live_e sym step
  have ax := gr_axes sym zero ne loc
  have s := sx_graph sym zero ne
  have rot := gr_orient s turn
  have z := (s.origin o).mp zero
  have self : ¬ sx_quiet Q e e := fun q => zero e (((ex_contact sym step loc.1).2 _ _ step.2.1).mpr q)
  obtain ⟨a,ae⟩ := (ex_contact sym step loc.1).1
  obtain ⟨f,nf,ef⟩ := sx_live ne loc.1
  have live : ¬ Origin (Links (sx_edges Q e o)) f := fun h => nf ((s.origin f).mpr h)
  obtain ⟨x,xf⟩ := tr_filled z ax rot ((s _ _).mp (sym _ _ ae)) live
  obtain ⟨y,xy⟩ := step.1.total x
  have test (k : X) : (∃ t, Radial (Links (sx_edges Q e o)) e t ∧
      Links (sx_edges Q e o) k t) ∨ sx_quiet (Links (sx_edges Q e o)) e k :=
    (ex_decide sym step loc.1 k).imp (fun ⟨t,r,h⟩ =>
      ⟨t,(s.radial _ _).mp r,(s _ _).mp h⟩) (sc_transfer s).mp
  rcases gr_split z (fun h => ne ((s.origin e).mpr h)) ax rot (tr_layers s loc.1)
      (fun q => self ((sc_transfer s).mpr q)) (parallel_under s step.1) step.2.1 test
      live ((sc_transfer s).mp ef) xy with ⟨w,r,ww⟩|same
  · exact .inl ⟨w,(s.radial e w).mpr r,ww⟩
  exact .inr ⟨step.1,step.2.1,⟨f,x,y,ef,xy,(s _ _).mpr xf,
    (s _ _).mpr ((same f (.inl rfl)).mp xf)⟩,step.2.2⟩

/-- A bare step with no stationary axial point yields the old geometric
    contact test, before any commutativity test or arithmetic. -/
theorem gr_step (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (more : ∀ x, Radial Q e x → ¬ M x x) : tr_step Q e o M :=
  (gr_step_or sym step loc turn).resolve_left fun ⟨x,r,h⟩ => more x r h

#print axioms gr_step_or
#print axioms gr_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
