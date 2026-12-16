import ExtendSelection
import ExtendMarkov
import ExtendWitness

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

namespace ExtensionTest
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

theorem logical_strength (F : X → X → X) (s : ExtensionTest.Test F e f o) :
    let P := Links (Entries F)
    let bounds := ∀ x, SquareValue P e f x → ∃ t, Positive P e t ∧ NormBelow P e f x t
    let disjoint := ∀ x y, Radial P e x → Radial P e y → x ≠ y →
      ∃ a, Positive P e a ∧ ∀ u, Radial P e u → Ball P e u x a → Ball P e u y a → False
    let markov := ∀ bits : Nat → Bool, ¬ ¬ (∃ n, bits n=true) → ∃ n, bits n=true
    let lpo := ∀ bits : Nat → Bool, (∀ n, bits n=false) ∨ ∃ n, bits n=true
    (∀ bits : Nat → Bool, (∀ n, bits n=false) ∨ ¬ (∀ n, bits n=false)) ∧
      (bounds ↔ markov) ∧ (bounds ↔ lpo) ∧ (disjoint ↔ markov) ∧ (disjoint ↔ lpo) := by
  have a := (ExtensionTest.criterion F).mp s
  exact ⟨orbit_wlpo F a,bounds_iff_markov F a,bounds_iff_search F a,
    disjoint_iff_markov F a,disjoint_iff_search F a⟩

theorem repeats (F : X → X → X) (l : LocalReturn F e f o) (n : Nat) :
    let s := ReflectionTest.start F l
    let t := tower s n
    let T := Entries t.2.val.1
    let C := ∃ v, Copies F e o v ∧ Extends F e o v
    let D := ∃ v, Copies t.2.val.1 t.2.val.2.1 t.2.val.2.2.2 v ∧
      Extends t.2.val.1 t.2.val.2.1 t.2.val.2.2.2 v
    (D ↔ C) ∧ VerifiedBit T (D ↔ C) ∧
      (VerifiedBit T C ↔ ClosedTable (Entries (tower s (n+1)).2.val.1)) := by
  intro s t T C D
  have r := (ReflectionTest.local_iff _).mp t.2.property
  have b := ExtensionTest.recover F ((ReflectionTest.local_iff F).mp l)
  have h := (ExtensionTest.recover _ r).trans ((OrbitTest.repeats F l n).1.trans b.symm)
  have v := (OrbitTest.repeats F l n).2.2
  exact ⟨h,(r.source.verified _).mpr h,(r.source.verified _).trans
    (b.trans ((r.source.verified _).symm.trans v))⟩

theorem existence :
    (∃ (X : Type) (F : X → X → X) (e f o : X), ExtensionTest.Test F e f o) ↔
    ∃ (Y : Type) (G : Y → Y → Y), ClosedTable (Entries G) ∧ WholeComparison (Entries G) := by
  apply Iff.trans _ OrbitTest.existence
  constructor
  · rintro ⟨_,F,_,_,_,w⟩
    exact ⟨_,F,_,_,_,(ExtensionTest.criterion F).mp w⟩
  rintro ⟨_,F,_,_,_,w⟩
  exact ⟨_,F,_,_,_,(ExtensionTest.criterion F).mpr w⟩

theorem recorded_existence :
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T (
        (∃ (X : Type) (F : X → X → X) (e f o : X), ExtensionTest.Test F e f o) ↔
        ∃ (Y : Type) (G : Y → Y → Y), ClosedTable (Entries G) ∧ WholeComparison (Entries G)) :=
  record_in_solutions _ ExtensionTest.existence

#print axioms logical_strength
#print axioms repeats
#print axioms existence
#print axioms recorded_existence
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
