import AxisStill
import AxisTouch
import AxisRows
import AxisLift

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s d : X}

namespace RealAxis
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

theorem stationary_iff_extends (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : Copies F e o t) :
    Stationary (Links (Entries F)) e ↔ ExtensionTest.Extends F e o t := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have ft := flag_tests d
  have fp := flag_spine p
  have anc := ft.1.geometry.anchor
  have cov := OrbitTest.row_cover F r (pair_rows_all r h)
  have m0 := twin_mobile ft (flag_twin d)
  obtain ⟨i,gi⟩ := cover_generator m0 cov
  have turn := (generator_iff m0).mp gi
  have basic : Basis.Basic (FlagPlane (Links (Entries F)) e f) (east p) (north p) i :=
    ⟨turn.panel,Polar.no_return fp anc,turn.turn⟩
  have m := on_turn m0 turn
  have loc := (norm_recover ft (flag_twin d) cov).2.1.1
  have lft := flag_lift p
  apply (stationary_iff d).trans
  exact (lift_contact_iff lft p (ae:=east p) rfl).symm.trans
    ((contact_iff basic fp anc m loc).trans
      ((lift_unit_iff lft p (ae:=east p) rfl).trans (unit_iff_extends F r h)))

theorem criterion (F : X → X → X) :
    RealAxis.Test F e f o ↔ ExtensionTest.Test F e f o := by
  constructor
  · rintro ⟨l,⟨t,h⟩,balls⟩
    exact ⟨l,t,h,(stationary_iff_extends F ((ReflectionTest.local_iff F).mp l) h).mp balls⟩
  rintro ⟨l,t,h,all⟩
  exact ⟨l,⟨t,h⟩,(stationary_iff_extends F ((ReflectionTest.local_iff F).mp l) h).mpr all⟩

/- The geometric condition exactly characterizes exchanging the order of
   finite observation and persistent evaluation on the whole table. -/
theorem commute (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : Copies F e o t) :
    let K := Entries F
    Stationary (Links K) e ↔ ∀ U, RankTest.Readout F e o U →
      ∀ x y z, (∀ k, Mark (Links K) e k → PrefixRedo K e U k x y z) ↔ Redo K e U x y z :=
  (stationary_iff_extends F r h).trans (exchange_iff r h)

theorem existence :
    (∃ (X : Type) (F : X → X → X) (e f o : X), RealAxis.Test F e f o) ↔
    ∃ (Y : Type) (G : Y → Y → Y), Flow.ClosedTable (Entries G) ∧ WholeComparison (Entries G) := by
  apply Iff.trans _ ExtensionTest.existence
  exact exists_congr fun _ => exists_congr fun F => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => criterion F

#print axioms stationary_iff_extends
#print axioms criterion
#print axioms commute
#print axioms existence
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
