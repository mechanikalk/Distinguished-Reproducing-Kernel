import ReturnPolarityPoleRecover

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

/-- Apply the same measurement rule to either table on its own.
    The recovered compact quadrance and spread agree pointwise,
    including the unit on every spread diagonal. -/
theorem po_pole_meter (g : gr_return Q e o M) (r : uf_reply Q e o K L) :
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
    (∀ x z, ReadS L x x z ↔ z=e) ∧ ¬ Pole K ∧ Pole L := by
  obtain ⟨p,c⟩ := ex_reconstruct (gr_exact.mp g)
  obtain ⟨k,_⟩ := (uf_test g).mp r
  obtain ⟨_,_,_,row,pole,_⟩ := po_pole_reply g r
  obtain ⟨_,cr,unit,no,eq⟩ := ir_mark p c
  have dk := k.table
  have dl := (po_pole_edges g r).2
  have edge : Equivalent (TableEdges L) (TableEdges K) :=
    fun x y => (dl x y).symm.trans ((eq x y).symm.trans (dk x y).symm)
  have atL (U : X → Prop) : (∃ a b, ConstantRow L a b ∧ U b) ↔ U e :=
    ⟨fun ⟨a,b,h,t⟩ => ((row a b).mp h).2 ▸ t,
      fun t => ⟨o,e,(row o e).mpr ⟨rfl,rfl⟩,t⟩⟩
  have atK (U : X → Prop) : (∃ a b, ConstantRow K a b ∧ U b) ↔ U e :=
    ⟨fun ⟨a,b,h,t⟩ => unit _ _ ((k.row a b).mp h) ▸ t,
      fun t => ⟨o,e,(k.row o e).mpr cr,t⟩⟩
  have s : Agree (ReadS L) (ReadS K) := fun x y z =>
    (atL (fun b => Angle (TableEdges L) b true x y z)).trans
      ((exists_congr fun _ => measure_under edge true).trans
        (atK (fun b => Angle (TableEdges K) b true x y z)).symm)
  refine ⟨?_,s,fun x z => (s x x z).trans (uf_meter g r x z),fun h => no (k.pole.mp h),pole⟩
  intro x y z
  exact (atL (fun b => Distance (TableEdges L) b true x y z)).trans
    ((exists_congr fun _ => measure_under edge true).trans
      (atK (fun b => Distance (TableEdges K) b true x y z)).symm)

#print axioms po_pole_meter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
