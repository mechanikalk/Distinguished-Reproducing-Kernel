import ReturnShiftPair
import ReturnShiftEdge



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


variable {L A B : X → X → X → Prop}

/-- Every live compact label is attainable in the two reversed shifts,
    with the very same answer on both sides. -/
theorem sh_old_both (du : Partners K L e f o) (h : K x y t)
    (hit : Links L t w) :
    ∃ a b, RowChart (Links K) e f o x y a ∧ RowChart (Links K) e f o y x b ∧
      L a y t ∧ L x b t := by
  have r := datum_returns_at du.1
  obtain ⟨p,anc,_,_⟩ := geometry r
  obtain ⟨v,wv⟩ := (negate_bridge p).left w
  have miss : ¬ Links K x y := by
    intro edge
    have eq := datum_functional r.datum _ _ _ _ h ((compact_link r).mpr edge)
    exact p.origin v (eq ▸ ((sh_col du wv t).mp hit))
  obtain ⟨a,g⟩ := (row_domain p anc x y).mpr miss
  obtain ⟨b,j⟩ := (row_domain p anc y x).mpr (fun yx => miss (links_swap yx))
  obtain ⟨d,yx⟩ := Escape.table_value r y x
  obtain ⟨c,xc⟩ := du.2.1 x b
  have ad := sh_pre_flip r ((sd_pair_dual du b x d).mp ((sh_cell du j).mp yx))
    ((sd_pair_dual du x b c).mp xc)
  have eq := adjoint_unique p ad (Cycle.flip r yx h)
  exact ⟨a,b,g,j,(sh_cell du g).mp h,eq ▸ xc⟩

/-- Distinct labels already emitted by the reciprocal table are
    separated by its own incidence profiles. -/
theorem sh_old_same (du : Partners K L e f o) (h : L a b z) (g : K x y t)
    (row : SameRow (Links L) z t) : z=t := by
  have r := datum_returns_at du.1
  obtain ⟨c,ce⟩ := nx_positive du h
  apply sh_same r ce g
  intro w
  obtain ⟨v,vw⟩ := (negate_bridge r.spine).right w
  exact (sh_col du vw z).symm.trans ((row v).trans (sh_col du vw t))

#print axioms sh_old_both
#print axioms sh_old_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
