import ActionCriterion
import ActionConverse
import ReturnIterate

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
variable {B : X → X → X} {k s : X}

namespace ActionFrame
open SymReturn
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

variable {F : X → X → X}

/- For a graph, focus supplies every paired report. Conversely, the
   reports recover copying and thus focus. -/
theorem function_bridge (F : X → X → X) :
    Active (Entries F) e f o ↔ SymReturn.Restart F e f o := by
  apply (active_again (Entries F)).trans
  constructor
  · rintro ⟨focus,sw,eq,next⟩
    have r := local_return focus sw eq
    exact ⟨(ReflectionTest.local_iff F).mpr r,
      fun M N _ g mv => report_run r focus ⟨M,N,g,mv⟩,next⟩
  rintro ⟨l,report,next⟩
  have r := (ReflectionTest.local_iff F).mp l
  obtain ⟨_,cp⟩ := (SymReturn.copy_by_orbit r).mpr report
  exact ⟨focus_of_copy r cp,r.rawSwap,r.2,next⟩

theorem function_existence :
    (∃ (X : Type) (F : X → X → X) (e f o : X), Active (Entries F) e f o) ↔
    ∃ (Y : Type) (G : Y → Y → Y), Flow.ClosedTable (Entries G) ∧ WholeComparison (Entries G) := by
  apply Iff.trans _ SymReturn.existence
  exact exists_congr fun _ => exists_congr fun F => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => function_bridge F

theorem function_trajectory (s : Active (Entries F) e f o) :
    ∃ (U : X → X → Prop) (A : Nat → X → X → X → Prop), A 0 = Entries F ∧
      ∀ n, A (Nat.succ n) = Redo (A n) e U ∧ MotionTest.Trace (Links (A n)) e U ∧
        Agree (Entries F) (A n) :=
  SymReturn.can_iterate ((function_bridge F).mp s)

theorem function_selection (F : X → X → X) (s : Active (Entries F) e f o) :
    let K := Entries F
    let P := Links K
    let r := ((ActionFrame.criterion K).mp s).1
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    WholeComparison (Entries G) ∧ Flow.ClosedTable (Entries G) ∧
    (∃ j, Basis.Full (FlagPlane P e f) (east p) (north p) j ∧
      RealizesKernel (FlagPlane P e f) (east p) (north p) j (Entries G)) ∧
    ∀ (Y : Type) (J : Y → Y → Y) (l m n : Y), Active (Entries J) l m n →
      (∃ C, Between F J C) ∧ ∀ x, SymmetryTest.Fixed K x ↔
        ∃ y, SymmetryTest.Fixed (Entries J) y ∧
          ∀ D, Between F J D → (∀ z, D x z ↔ y=z) ∧ (∀ z, D z y ↔ x=z) := by
  intro K P r p G
  obtain ⟨_,_,_,_,_,_,_,_,_,whole,closed,plane,joint⟩ :=
    SymReturn.select_restart F ((function_bridge F).mp s)
  exact ⟨whole,closed,plane,fun Y J l m n a => joint Y J l m n ((function_bridge J).mp a)⟩

#print axioms function_bridge
#print axioms function_existence
#print axioms function_trajectory
#print axioms function_selection

end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

