import CrossRecover

/-! Selection inside the orbit conditions. The first theorem has no
functional choice of crossings, completeness of tables or cubic premise.
The return and uniqueness tests refer only to the unit entry. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

theorem cross_selection (src : OrbitSource K e f o)
    (twin : TwinRepresentative (Links K) e f) (grid : Restore (meaning (Links K) e f i) 1) :
    let P := Links K
    Agree K (CrossDual P e f true) ↔
      HasReturn P K e f o ∧ ∀ u v, K e e u → K e e v → u=v := by
  intro P
  have h := ((restore_grid_source_iff src twin).mp grid).geometry
  have eq : Agree (CrossDual P e f true) (Dual P e true) :=
    fun _ _ _ => cross_dual_iff h src.site.2.2.sweep
  have c := src.canonical.2.2.2.2
  exact Iff.trans
    ⟨fun g => c.mp (fun _ _ _ => (g _ _ _).trans (eq _ _ _)),
     fun r x y z => (c.mpr r x y z).trans (eq x y z).symm⟩
    (diagonal_return_iff src.diagonal)

theorem cross_selected (src : OrbitSource K e f o)
    (twin : TwinRepresentative (Links K) e f) (grid : Restore (meaning (Links K) e f i) 1)
    (ret : HasReturn (Links K) K e f o) (one : ∀ u v, K e e u → K e e v → u=v) :
    let P := Links K
    Agree K (CrossDual P e f true) ∧ WholeComparison K ∧
    (∀ L j a, ReturnsAt L e j a → Equivalent P (Links L) → Agree K L) ∧
    (∀ a, ∃ x, CrossValue P e f i a x ∧ ∀ y, CrossValue P e f i a y → y=x) ∧
    (Crossing P B → Flow.ClosedTable K ∧
      ∀ sign, Flow.ClosedTable (CrossDual P e f sign) ∧
        (WholeComparison (CrossDual P e f sign) ↔ sign=true)) := by
  intro P
  have r := (diagonal_return_iff src.diagonal).mpr ⟨ret,one⟩
  have h := ((restore_grid_source_iff src twin).mp grid).geometry
  have res := cross_return r twin grid
  refine ⟨(cross_selection src twin grid).mpr ⟨ret,one⟩,
    comparison_one.mpr ⟨_,_,_,r⟩,fun _ _ _ v eq => orbit_same_graph r v eq,res.2.1,?_⟩
  intro op
  have pair := crossing_pair h op
  exact ⟨(cross_compact_iff.mpr ⟨_,_,_,pair.1,res.2.2.1⟩).1,fun b =>
    ⟨(pair.2.1 b).1,(pair.2.1 b).2.2.2⟩⟩

#print axioms cross_selection
#print axioms cross_selected
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
