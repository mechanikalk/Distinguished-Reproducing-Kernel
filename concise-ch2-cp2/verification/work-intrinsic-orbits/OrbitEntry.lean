import OrbitSelection
import OrbitBounds
import OrbitWitness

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

namespace OrbitTest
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


theorem disjoint_lpo (F : X → X → X) (s : Test F e f o)
    (gap : let P := Links (Entries F)
      ∀ x y, Radial P e x → Radial P e y → x ≠ y →
        ∃ a, Positive P e a ∧ ∀ u, Radial P e u → Ball P e u x a → Ball P e u y a → False)
    (bits : Nat → Bool) : (∀ n, bits n=false) ∨ ∃ n, bits n=true := by
  have h := (criterion F).mp s
  have r := (ReflectionTest.local_iff F).mp s.1
  have bounded := (bounds_iff_disjoint F r h.2.2).mpr gap
  exact symmetry_lpo F h (fun x _ => bounded x) bits

theorem orbit_wlpo (F : X → X → X) (s : Test F e f o) (v : Nat → Bool) :
    (∀ n, v n=false) ∨ ¬ (∀ n, v n=false) :=
  SymmetryTest.symmetry_wlpo F ((criterion F).mp s) v

theorem repeats (F : X → X → X) (l : LocalReturn F e f o) (n : Nat) :
    let s := ReflectionTest.start F l
    let t := tower s n
    let T := Entries t.2.val.1
    (Lift t.2.val.1 t.2.val.2.1 t.2.val.2.2.2 ↔ Lift F e o) ∧
    VerifiedBit T (Lift t.2.val.1 t.2.val.2.1 t.2.val.2.2.2 ↔ Lift F e o) ∧
    (VerifiedBit T (Lift F e o) ↔ ClosedTable (Entries (tower s (n+1)).2.val.1)) := by
  intro s t T
  have r := (ReflectionTest.local_iff _).mp t.2.property
  have b := recover F ((ReflectionTest.local_iff F).mp l)
  have h := (recover _ r).trans ((SymmetryTest.repeats F l n).1.trans b.symm)
  have v := (SymmetryTest.repeats F l n).2.2
  exact ⟨h,(r.source.verified _).mpr h,(r.source.verified _).trans
    (b.trans ((r.source.verified _).symm.trans v))⟩

theorem existence :
    (∃ (X : Type) (F : X → X → X) (e f o : X), Test F e f o) ↔
    ∃ (Y : Type) (G : Y → Y → Y), ClosedTable (Entries G) ∧ WholeComparison (Entries G) := by
  apply Iff.trans _ SymmetryTest.existence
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

#print axioms disjoint_lpo
#print axioms orbit_wlpo
#print axioms repeats
#print axioms existence
#print axioms recorded_existence
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
