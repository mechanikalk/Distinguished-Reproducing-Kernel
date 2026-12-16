import ReturnNormLaw
import ReturnNormAxisDatum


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

theorem nr_binary :
    nr_axis_datum Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) :=
  nr_axis_equiv.trans dc_binary

/-- A direct equivalence between the two descriptions, including
    relations where distinct names represent the same transverse row.
    Only the reference axis needs distinct names. -/
theorem nr_bridge :
    nr_axis_datum Q ↔
      ∃ (Y : Type) (K : Y → Y → Y → Prop) (G : X → Y → Prop) (e : X) (E : Y),
        Bridge Q (Links K) G ∧ DistinctAxis Q e ∧ G e E ∧
        (∃ b, ∀ z, K b z E) ∧ WholeComparison K ∧ nr_test K := by
  constructor
  · intro test
    obtain ⟨e,o,g,c⟩ := nr_axis_equiv.mp test
    obtain ⟨p,Y,R,G,E,F,O,d,_,de,_,st,rep⟩ := ir_iff.mp ⟨g,c⟩
    obtain ⟨r,edge,_⟩ := sx_dual st
    exact ⟨Y,Dual R E true,G,e,E,
      ⟨d.left,d.right,fun a b => (d.edge a b).trans (edge _ _)⟩,
      p,de,⟨_,r.1.1⟩,nr_unmarked.mp (sx_solution st rep)⟩
  rintro ⟨Y,K,G,e,E,d,p,de,⟨b,row⟩,whole,test⟩
  obtain ⟨l,F,O,inpt⟩ := cl_unmarked.mp (nr_unmarked.mpr ⟨whole,test⟩)
  obtain ⟨r,hist⟩ := pp_exact.mp inpt
  have eq := datum_functional r.datum _ _ _ _ (row O) (positive_column r b)
  subst l
  have st := (start_realizes.mp (show RealizesTable (Links K) E F O K from
    ⟨r.datum,r.expand.edges⟩)).1
  have base := (ir_relax.mp (sc_base_of st)).2
  obtain ⟨o,dO⟩ := d.right O
  exact nr_axis_equiv.mpr ⟨e,o,ir_base_map d.flip de dO base,
    ir_cycle_map d.flip de dO p base (sc_cycle_of st ((rl_history r).mpr hist))⟩

theorem nr_growth (r : ReturnsAt K e f o) :
    nr_test K ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T :=
  ((nr_history r).trans (cl_iff r).symm).trans (cl_finite_iff r)

#print axioms nr_binary
#print axioms nr_bridge
#print axioms nr_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
