import ReturnCoRigid

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Intermediate geometry uses ordinary incidence bridges. -/
def co_stage (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (∃ M, ex_shift Q e o M) ∧
    (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o

theorem co_stage_of (g : co_process Q e o G) : co_stage Q e o :=
  ⟨g.1,co_origin g,⟨G,g.2.1⟩,g.2.2.2.2.1.1,co_axis (co_id g)⟩

theorem co_axes (g : co_stage Q e o) : AxisOrbit (sx_edges Q e o) e o := by
  obtain ⟨sym,zero,⟨_,step⟩,_,axis⟩ := g
  have ne := ex_live_e sym step
  have h := sx_graph sym zero ne
  apply rl_axes_from _ ((h.origin o).mp zero) (fun z => ne ((h.origin e).mpr z))
  intro a ra
  rcases axis a ((h.radial _ _).mpr ra) with eq|⟨⟨_,_,m,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨_,_,sc_link sym h m,ea⟩,fun b row =>
    pin b fun t => (h a t).trans ((row t).trans (h b t).symm)⟩

theorem co_distinct (g : co_stage Q e o) : DistinctAxis Q e := by
  have ax := co_axes g
  obtain ⟨sym,zero,⟨_,step⟩,_,axis⟩ := g
  have ne := ex_live_e sym step
  have h := sx_graph sym zero ne
  intro x y rx row
  rcases axis x rx with eq|⟨_,pin⟩
  · subst x
    exact ax.pin (fun z => ne ((h.origin _).mpr z))
      ((h.origin y).mp (fun t u => zero t ((row t).mp u)))
  exact pin y fun t => (row t).symm

/-- Move to the reference axis to decide whether a row is empty.
    The displacement gives a contact at the reference. -/
theorem co_split (g : co_stage Q e o) (x : X) :
    Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨sym,zero,⟨_,step⟩,turn,axis⟩ := g
  obtain ⟨a,_,d,xa,b,rb,row⟩ := turn x
  have move := d.origin xa
  rcases axis b rb with eq|⟨⟨_,_,m,eb⟩,_⟩
  · subst b
    exact .inl (move.mpr (fun t h => zero t ((row t).mpr h)))
  exact .inr fun z => ex_live_e sym step
    ((sc_origin m eb).mpr (fun t h => move.mp z t ((row t).mp h)))

theorem co_resolve (g : co_stage Q e o) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y := by
  obtain ⟨_,d⟩ := g.2.2.1
  obtain ⟨x,xy⟩ := d.1.onto y
  rcases d.2.2 x y xy with xe|h
  · exact .inr (((ex_contact_of g.1 d (fun t _ => g.2.1 t)).2 _ _ xy).mp xe)
  exact .inl h

#print axioms co_stage
#print axioms co_stage_of
#print axioms co_axes
#print axioms co_distinct
#print axioms co_split
#print axioms co_resolve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
