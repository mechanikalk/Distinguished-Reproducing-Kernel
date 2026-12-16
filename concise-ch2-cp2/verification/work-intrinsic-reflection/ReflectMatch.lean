import ReflectLift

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

/- A representative of the involution pairs each emitted point with
   its partner. Forgetting those partners recovers the same graph. -/
theorem paired_source_iff (twin : TwinRepresentative Q e f) :
    PairedRun Q e f U ↔ Continuity.Source Q e U := by
  constructor
  · rintro ⟨i,gen,pr,fast,live⟩
    exact ⟨⟨i,gen,pr⟩,fast,paired_live live⟩
  rintro ⟨⟨i,gen,pr⟩,fast,live⟩
  exact ⟨i,gen,pr,fast,paired_of_twin twin live⟩

theorem twin_meets_iff (d : DualTests Q e f o) (twin : TwinRepresentative Q e f) :
    Fibres.Meets Q e f ↔ ∃ j, Three Q e f j := by
  have m₀ := twin_mobile d twin
  have hit (x : X) : (∃ U, PairedRun Q e f U ∧ Intersects Q e U x) ↔
      Continuity.Realized Q e x :=
    exists_congr fun _ => and_congr (paired_source_iff twin) Iff.rfl
  have unit := constant_alone_iff m₀ (x:=e) (.inl rfl)
  constructor
  · rintro ⟨exist,c,one⟩
    have cov : Continuity.Cover Q e := fun x y rx ry edge =>
      (c x y rx ry edge).imp (hit x).mp (hit y).mp
    have fill : Filled Q e := fun U src => exist U ((paired_source_iff twin).mpr src)
    have set := (sight_settled m₀ cov).mpr ⟨fill,(one_source_iff_separated m₀ cov).mpr
      (unit.mp one)⟩
    obtain ⟨⟨j,gen⟩,all⟩ := (basis_all m₀).mp ⟨cov,set⟩
    exact ⟨j,(all j gen).inputs⟩
  rintro ⟨j,h⟩
  have b := Basis.intrinsic_iff.mpr h
  have cov := (cover_iff m₀ b.turning).mpr b.cover
  have set := (settled_iff (on_turn m₀ b.turning) b.turning).mpr b.limits
  obtain ⟨fill,one⟩ := (sight_settled m₀ cov).mp set
  exact ⟨fun U run => fill U ((paired_source_iff twin).mp run),
    fun x y rx ry edge => (cov x y rx ry edge).imp (hit x).mpr (hit y).mpr,
    unit.mpr ((one_source_iff_separated m₀ cov).mp one)⟩

/- On flags the involution is already available. Transfer the three
   conditions across the recovered incidence with the same generator. -/
theorem lift_matching (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    Matching (Links (Entries G)) (east p) (north p) ↔ Matching (Links (Entries F)) e f := by
  intro p G
  have d := r.source.diagonal.tests
  have eq := lift_edges F r
  have df := flag_tests d
  have dg := move_tests df eq
  have twin := gap_twin df eq (flag_twin d)
  apply ((Marks.matching_iff dg).trans (twin_meets_iff dg twin)).trans
  apply Iff.trans _ ((Marks.matching_iff d).trans (Fibres.meets_iff d)).symm
  exact exists_congr fun _ => ⟨fun h => transfer_three h eq.reverse,fun h => transfer_three h eq⟩

#print axioms paired_source_iff
#print axioms twin_meets_iff
#print axioms lift_matching
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
