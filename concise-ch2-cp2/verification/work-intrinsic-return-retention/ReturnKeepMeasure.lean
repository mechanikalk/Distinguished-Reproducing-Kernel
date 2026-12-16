import ReturnKeepConverge
import ReturnKeepGauge
import ReturnKeepFlat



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


/-- Every constant label occurs as a diagonal spread, even before
    commutativity has been proved. -/
theorem kp_meter {T : X → Prop} (g : Expansion Q L e f o T)
    (row : ConstantRow L o z) : ReadS L o o z :=
  ⟨o,z,row,o,(measure_under (kp_flat g) true).mpr
    (kp_gauge g.spine (g.label_axis ⟨o,e,row e⟩) (kp_live g row))⟩

theorem kp_one (h : kp_keep K L) (all : ∀ x y, ∃ z, K x y z)
    (cal : ∀ v a, ConstantRow K v a → ∀ z, ReadS L v v z → z=a) :
    WholeComparison K ∧ Agree K L := by
  obtain ⟨e,f,o,w,g⟩ := kp_reply h
  have un (z : X) (row : ConstantRow L o z) := cal o e w.1 z (kp_meter g row)
  have same : Agree K L := by
    intro x y z
    refine ⟨h.2.1 x y z,?_⟩
    intro cell
    obtain ⟨u,k⟩ := all x y
    exact kp_functional w g un _ _ _ _ (h.2.1 _ _ _ k) cell ▸ k
  exact ⟨kp_whole h.1 same,same⟩

theorem kp_calibrated : WholeComparison K ↔
    (∀ x y, ∃ z, K x y z) ∧
    ∃ L, kp_keep K L ∧ ∀ v a, ConstantRow K v a → ∀ z, ReadS L v v z → z=a := by
  refine ⟨?_,fun ⟨all,_,h,cal⟩ => (kp_one h all cal).1⟩
  intro w
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  obtain ⟨L,l,_⟩ := one_reply.mp w
  obtain ⟨_,_,_,s⟩ := comparison_one.mp (w.fold l).1
  refine ⟨Escape.table_value r,L,kp_retain w l,?_⟩
  intro v a row z hit
  have cr : ConstantRow L v a := fun y => (MatchesAll.same w l v y a).mp (row y)
  exact (((dg_read s).1 v z).mp hit).trans ((datum_sound s.datum).constant a cr).2.symm

#print axioms kp_meter
#print axioms kp_one
#print axioms kp_calibrated
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
