import BinaryLaw
import BinaryReports
import BinaryMove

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

namespace Binary
open EdgeTest hiding Reports
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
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

open Common (Restrict)

theorem edges (r : RealizesTable Q e f o K) : Equivalent Q (Links K) :=
  fun x y => (r.2 x y).trans (datum_links r.1 x y).symm

theorem recover (p : Law Q e f o) :
    RealizesTable Q e f o (Dual Q e true) ∧ Repeat.Law (Dual Q e true) e f o := by
  obtain ⟨d,c⟩ := analyse p
  have eq := (tests_reconstruct d).both.1
  have k := (tests_pair d).1
  exact ⟨⟨k,eq⟩,(reports_iff (datum_returns_at k)).mpr (move (edges ⟨k,eq⟩) c)⟩

theorem reflect (eq : Equivalent Q (Links K)) (h : Repeat.Law K e f o) :
    Law Q e f o := by
  have r := ((Repeat.criterion K).mp h).1
  exact write (move_tests r.source.diagonal.tests eq.reverse)
    (move eq.reverse ((reports_iff r).mp h))

theorem criterion (Q : X → X → Prop) :
    Law Q e f o ↔ ∃ K, Equivalent Q (Links K) ∧ Repeat.Law K e f o := by
  constructor
  · intro p
    obtain ⟨r,s⟩ := recover p
    exact ⟨_,edges r,s⟩
  rintro ⟨_,eq,h⟩
  exact reflect eq h

theorem compare (p : Law Q e f o) (eq : Equivalent Q (Links L)) (q : Repeat.Law L a b c) :
    c=o ∧ (Agree (Dual Q e true) L ↔ e=a) ∧ (∃ D, Corresponds D (Dual Q e true) L) ∧
      ∀ D, Corresponds D (Dual Q e true) L ↔ Bridge Q Q D ∧ D e a := by
  have r := ((Repeat.criterion L).mp q).1
  have src : RealizesTable Q a b c L := ⟨r.datum,fun x y => (eq x y).trans (datum_links r.datum x y)⟩
  have t := (analyse p).1
  have z : Origin Q c := fun w h => r.spine.origin _ ((eq _ _).mp h)
  exact ⟨t.1.geometry.spine.pin z,geometry_normalization (recover p).1 src⟩

theorem unique (p : Law Q e f o) :
    (Equivalent Q (Links K) ∧ Repeat.Law K e f o) ↔ Agree K (Dual Q e true) := by
  constructor
  · rintro ⟨eq,q⟩
    have r := ((Repeat.criterion K).mp q).1.datum
    exact (tests_unique (analyse p).1 r (fun x y => (eq x y).trans (datum_links r x y))).2
  intro a
  obtain ⟨r,s⟩ := recover p
  have b : Agree (Dual Q e true) K := fun x y z => (a x y z).symm
  exact ⟨fun x y => (edges r x y).trans (or_congr (b.edges x y) (b.edges y x)),Repeat.along s b⟩

theorem unmarked (Q : X → X → Prop) :
    (∃ e f o, Law Q e f o) ↔ ∃ K, Equivalent Q (Links K) ∧ ∃ e f o, Repeat.Law K e f o := by
  constructor
  · rintro ⟨e,f,o,h⟩
    obtain ⟨_,r,s⟩ := (criterion Q).mp h
    exact ⟨_,r,e,f,o,s⟩
  rintro ⟨_,r,_,_,_,s⟩
  exact ⟨_,_,_,reflect r s⟩

#print axioms recover
#print axioms reflect
#print axioms criterion
#print axioms compare
#print axioms unique
#print axioms unmarked

end Binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
