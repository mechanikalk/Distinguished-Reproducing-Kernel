import MotionSelection
import MotionWitness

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

namespace MotionTest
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


theorem closed_iff (F : X → X → X) (l : LocalReturn F e f o) :
    Reproduces (Entries F) e o ↔
    ∃ n, ClosedTable (Entries (tower (ReflectionTest.start F l) n).2.val.1) := by
  have r := (ReflectionTest.local_iff F).mp l
  exact (reproduction_iff r).trans
    ((ReflectionTest.balance_iff r.source.diagonal.tests).trans
      (some_iff (ReflectionTest.start F l)).symm)

theorem repeats (F : X → X → X) (l : LocalReturn F e f o) (n : Nat) :
    let s := ReflectionTest.start F l
    let t := tower s n
    let T := Entries t.2.val.1
    let K := Entries F
    (Reproduces T t.2.val.2.1 t.2.val.2.2.2 ↔ Reproduces K e o) ∧
    VerifiedBit T (Reproduces T t.2.val.2.1 t.2.val.2.2.2 ↔ Reproduces K e o) ∧
    (VerifiedBit T (Reproduces K e o) ↔ ClosedTable (Entries (tower s (n+1)).2.val.1)) := by
  intro s t T K
  have d := ((ReflectionTest.local_iff F).mp l).source.diagonal.tests
  have r := (ReflectionTest.local_iff _).mp t.2.property
  have m : Reproduces K e o ↔ matched s :=
    (reproduction_iff ((ReflectionTest.local_iff F).mp l)).trans (ReflectionTest.balance_iff d)
  have h := (reproduction_iff r).trans ((ReflectionTest.balance_iff r.source.diagonal.tests).trans
    ((at_stage s n).2.2.1.trans m.symm))
  exact ⟨h,(r.source.verified _).mpr h,(r.source.verified _).trans (m.trans (eventual s n).symm)⟩

theorem existence :
    (∃ (X : Type) (F : X → X → X) (e f o : X), Test F e f o) ↔
    ∃ (Y : Type) (G : Y → Y → Y), ClosedTable (Entries G) ∧ WholeComparison (Entries G) := by
  apply Iff.trans _ exists_selection
  constructor
  · rintro ⟨_,F,_,_,_,w⟩
    exact ⟨_,F,_,_,_,(criterion F).mp w⟩
  rintro ⟨_,F,_,_,_,w⟩
  exact ⟨_,F,_,_,_,(criterion F).mpr w⟩

theorem recorded_existence :
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T (
        (∃ (X : Type) (F : X → X → X) (e f o : X), Test F e f o) ↔
        ∃ (Y : Type) (G : Y → Y → Y), ClosedTable (Entries G) ∧ WholeComparison (Entries G)) :=
  record_in_solutions _ existence

#print axioms closed_iff
#print axioms repeats
#print axioms existence
#print axioms recorded_existence
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
