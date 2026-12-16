import FiniteLift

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

/- Both sides test the same unit expressions. At a fixed table the
   quantifier exchange suffices to recover a centre even for lists
   initially known only to be pairwise compatible. -/
theorem finite_iff_stationary (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : Copies F e o t) :
    FiniteCentres (Links (Entries F)) e ↔ Stationary (Links (Entries F)) e := by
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
  apply (lift_finite_iff lft p (ae:=east p) rfl).symm.trans
  have move := (stationary_iff d).trans
    ((lift_contact_iff lft p (ae:=east p) rfl).symm.trans (stationary_iff ft).symm)
  apply Iff.trans _ move.symm
  refine ⟨fun a => ?_,finite_of_stationary fp m⟩
  exact (stationary_iff ft).mpr ((contact_iff basic fp anc m loc).mpr
    (units_of_finite basic ft m loc a))

theorem finite_iff_commute (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : Copies F e o t) :
    let K := Entries F
    FiniteCentres (Links K) e ↔ ∀ U, RankTest.Readout F e o U →
      ∀ x y z, (∀ k, Mark (Links K) e k → PrefixRedo K e U k x y z) ↔ Redo K e U x y z :=
  (finite_iff_stationary F r h).trans (commute F r h)

theorem finite_criterion (F : X → X → X) :
    (LocalReturn F e f o ∧ (∃ t, Copies F e o t) ∧ FiniteCentres (Links (Entries F)) e) ↔
      RealAxis.Test F e f o := by
  constructor
  · rintro ⟨l,⟨t,h⟩,c⟩
    exact ⟨l,⟨t,h⟩,(finite_iff_stationary F ((ReflectionTest.local_iff F).mp l) h).mp c⟩
  rintro ⟨l,⟨t,h⟩,c⟩
  exact ⟨l,⟨t,h⟩,(finite_iff_stationary F ((ReflectionTest.local_iff F).mp l) h).mpr c⟩

#print axioms finite_iff_stationary
#print axioms finite_iff_commute
#print axioms finite_criterion
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
