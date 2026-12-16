import FibreRun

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

namespace Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

theorem settled_on_flags (d : DualTests Q e f o) :
    let p := d.1.geometry.spine
    let R := FlagPlane Q e f
    Meets Q e f ↔ Continuity.Cover R (east p) ∧ Continuity.Settled R (east p) := by
  intro p R
  have m := twin_mobile (flag_tests d) (flag_twin d)
  constructor
  · rintro ⟨h,c,u⟩
    have cov := (meets_cover d).mp c
    exact ⟨cov,(sight_settled m cov).mpr ⟨(meets_filled d).mp h,
      (one_source_iff_separated m cov).mpr ((unit_alone_iff d).mp u)⟩⟩
  rintro ⟨cov,s⟩
  obtain ⟨h,one⟩ := (sight_settled m cov).mp s
  exact ⟨(meets_filled d).mpr h,(meets_cover d).mpr cov,
    (unit_alone_iff d).mpr ((one_source_iff_separated m cov).mp one)⟩

theorem meets_iff (d : DualTests Q e f o) :
    let p := d.1.geometry.spine
    Meets Q e f ↔ ∃ i, Three (FlagPlane Q e f) (east p) (north p) i := by
  intro p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  apply (settled_on_flags d).trans
  constructor
  · intro h
    obtain ⟨⟨i,gi⟩,all⟩ := (basis_all m).mp h
    exact ⟨_,(all i gi).inputs⟩
  rintro ⟨i,h⟩
  have b := Basis.intrinsic_iff.mpr h
  exact ⟨(cover_iff m b.turning).mpr b.cover,(settled_iff (on_turn m b.turning) b.turning).mpr b.limits⟩

theorem meets_readings (d : DualTests Q e f o) (g : RowGraph Q e f o A) :
    Meets Q e f ↔ Columns Q e f A ∧ InhabitedReadings Q e f A :=
  (meets_iff d).trans (paired_three_iff d g).symm

/- Return from uniqueness at the unit to uniqueness for every allowed
   stream on the original carrier, including the nonstationary ones. -/
theorem exact_hit (d : DualTests Q e f o) (h : Meets Q e f) (run : PairedRun Q e f U) :
    ∃ x, Intersects Q e U x ∧ ∀ y, Intersects Q e U y → y=x := by
  have m := twin_mobile (flag_tests d) (flag_twin d)
  obtain ⟨src,eq⟩ := run_lift d run
  obtain ⟨a,hit,one⟩ := settled_point m ((settled_on_flags d).mp h).2 src
  refine ⟨a.point,(eq a).mp hit,?_⟩
  intro y v
  obtain ⟨b,rfl⟩ := (flag_lift d.1.geometry.spine).onto y
  exact congrArg Flag.point (one b ((eq b).mpr v))

theorem exact_column (d : DualTests Q e f o) (h : Meets Q e f) (run : PairedRun Q e f U) :
    ∃ x, Intersects Q e U x ∧
      ∀ y, (∀ z, Intersects Q e U z → Q y z) ↔ Q y x := by
  obtain ⟨x,v,one⟩ := exact_hit d h run
  exact ⟨x,v,fun y => ⟨fun all => all x v,fun u z w => (one z w).symm ▸ u⟩⟩

#print axioms settled_on_flags
#print axioms meets_iff
#print axioms meets_readings
#print axioms exact_hit
#print axioms exact_column
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
