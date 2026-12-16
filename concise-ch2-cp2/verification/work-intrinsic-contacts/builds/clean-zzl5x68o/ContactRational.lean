import ContactPlane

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
variable {B : X → X → X} {d g k s : X}

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Each rational centre on the flag plane lies over the marked ray.
   Hence its ball tests can be read on the original points. -/
theorem flag_determines (d : DualTests Q e f o) (a : Flag Q e f)
    (det : Readings.Determines (FlagPlane Q e f) (east d.1.geometry.spine) a) :
    Readings.Determines Q e a.point := by
  have p := d.1.geometry.spine
  have lft := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  have axis := lft.axis_iff (a:=east p) rfl
  have ratio := scalar_ratio lft p (ae:=east p) (af:=north p) (ao:=center p) rfl rfl rfl
  intro b rb tests
  obtain ⟨v,rfl⟩ := lft.onto b
  refine congrArg Flag.point (det v ((axis v).mpr rb) ?_)
  intro s t rs pt ball
  have radial := (axis s).mp (sr_axis m rs)
  have balls (y : Flag Q e f) := lift_ball_iff lft p (ae:=east p) rfl s y t radial
  exact (balls v).mpr (tests _ _ ((ratio s).mp rs)
    ((lift_positive_iff lft p (ae:=east p) rfl t).mp pt) ((balls a).mp ball))

theorem plane_distinguishes (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (u : UnitStreams Q e) (c : Columns Q e f A) : Readings.Distinguishes Q e A := by
  have p := d.1.geometry.spine
  have lft := flag_lift p
  let P := FlagPlane Q e f
  have gf : RowGraph P (east p) (north p) (center p)
      (RowQuadrance P (east p) (north p) (center p)) := .inl fun _ _ _ => Iff.rfl
  obtain ⟨_,full⟩ := (ContactsTest.plane_iff d g).mp ⟨u,c⟩
  have dist := full_distinguishes (flag_tests d) gf full
  have read := flag_reading_iff d (flag_tests d) g gf
  intro x y rx ry edge
  obtain ⟨a,rfl⟩ := lft.onto x
  obtain ⟨b,rfl⟩ := lft.onto y
  exact (dist a b ((read a a).mpr rx) ((read b b).mpr ry) edge).imp
    (flag_determines d a) (flag_determines d b)

/- Norm comparison is an existential test using the diagonal pairing
   and addition. Surjectivity lifts both witnesses. -/
theorem flag_compares_iff (d : DualTests Q e f o) (x y : Flag Q e f) :
    Compares (FlagPlane Q e f) (east d.1.geometry.spine) x y ↔ Compares Q e x.point y.point := by
  have h := d.1.geometry
  have p := h.spine
  have lft := flag_lift p
  have order (a b : Flag Q e f) :
      NormTest (FlagPlane Q e f) (east p) a b ↔ NormTest Q e a.point b.point :=
    lft.witness fun _ => lft.witness fun _ =>
      and_congr (lft.projective_pair p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl h.anchor)
        (lft.projective_plus p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl)
  exact or_congr (order x y) (order y x)

theorem plane_comparable (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (u : UnitStreams Q e) (c : Columns Q e f A) : Readings.Comparable Q e A := by
  have p := d.1.geometry.spine
  have lft := flag_lift p
  let P := FlagPlane Q e f
  have gf : RowGraph P (east p) (north p) (center p)
      (RowQuadrance P (east p) (north p) (center p)) := .inl fun _ _ _ => Iff.rfl
  obtain ⟨_,full⟩ := (ContactsTest.plane_iff d g).mp ⟨u,c⟩
  have cmp := (full_order (flag_tests d) gf full).2
  have read := flag_reading_iff d (flag_tests d) g gf
  intro x y rx ry bad
  obtain ⟨a,rfl⟩ := lft.onto x
  obtain ⟨b,rfl⟩ := lft.onto y
  exact cmp a b ((read a a).mpr rx) ((read b b).mpr ry) (fun v => bad ((flag_compares_iff d a b).mp v))

#print axioms flag_determines
#print axioms plane_distinguishes
#print axioms flag_compares_iff
#print axioms plane_comparable
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
