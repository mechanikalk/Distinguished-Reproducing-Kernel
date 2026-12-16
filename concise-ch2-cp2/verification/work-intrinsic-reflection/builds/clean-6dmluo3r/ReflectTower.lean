import ReflectStage
import ReflectFixed
import ReflectClose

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
variable {B : X → X → X} {k s : X}

namespace ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- At all positive depths the same condition on the original incidence
   is necessary and sufficient. The initial carrier is kept separate. -/
theorem eventual (s : Stage) (n : Nat) :
    Flow.ClosedTable (Entries (tower s (n+1)).2.val.1) ↔ matched s := by
  let t := tower s n
  exact (lift_closed t.2.val.1 ((local_iff _).mp t.2.property)).trans
    (at_stage s n).2.2.1

theorem some_iff (s : Stage) :
    (∃ n, Flow.ClosedTable (Entries (tower s n).2.val.1)) ↔ matched s := by
  constructor
  · rintro ⟨n,c⟩
    exact (at_stage s n).2.2.1.mp
      (closed_matching _ ((local_iff _).mp (tower s n).2.property) c)
  exact fun m => ⟨1,(eventual s 0).mpr m⟩

theorem every_iff (s : Stage) :
    (∀ n, Flow.ClosedTable (Entries (tower s (n+1)).2.val.1)) ↔ matched s :=
  ⟨fun h => (eventual s 0).mp (h 0),fun m n => (eventual s n).mpr m⟩

theorem after_two (s : Stage) (n : Nat) :
    Rigid (tower s (n+2)).2.val.1 ↔ StableEquality s.1 := by
  let t := tower s n
  let r := (local_iff _).mp t.2.property
  exact (rigid_iff _ (lift_return _ r) (next_twin _ r) (turn_twice _)).trans
    ((stable_flag r.source.diagonal.tests.1.geometry.spine).trans (at_stage s n).2.2.2)

theorem cells_at_every_stage (s : Stage) (n : Nat) :
    let t := tower s n
    let F := t.2.val.1
    let G := (tower s (n+1)).2.val.1
    ∃ π : (tower s (n+1)).1 → t.1, (∀ x, ∃ y, π y=x) ∧
      (∀ x y z, G x y=z ↔ F (π x) (π y)=π z) ∧
      (∀ x y, (∀ z, G x z=G y z) ↔ ∀ z, F (π x) z=F (π y) z) ∧
      (∀ x y, (∀ z, G x z=G y z) ↔ ¬ x≠y) := by
  intro t F G
  let r := (local_iff F).mp t.2.property
  let p := r.source.diagonal.tests.1.geometry.spine
  let π := Flag.point (Q:=Links (Entries F)) (e:=t.2.val.2.1) (f:=t.2.val.2.2.1)
  have onto := (flag_lift p).onto
  refine ⟨π,onto,fun x y z => (flag_entries F r x y z).symm,?_,equality_on_rows G (lift_return F r)⟩
  intro x y
  constructor
  · intro h z
    obtain ⟨u,rfl⟩ := onto z
    exact congrArg π (h u)
  intro h z
  exact (flag_entries F r x z (G y z)).mp (h (π z))

#print axioms eventual
#print axioms some_iff
#print axioms every_iff
#print axioms after_two
#print axioms cells_at_every_stage
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
