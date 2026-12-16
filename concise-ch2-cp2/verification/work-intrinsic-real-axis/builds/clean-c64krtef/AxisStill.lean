import AxisLift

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
variable {B : X → X → X} {k s d : X}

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

/- A constant centre is tested at exactly the same marked radii as
   every printed centre. The radii are cofinal among all tolerances. -/
theorem marked_inside (d : DualTests Q e f o) (rz : Radial Q e z)
    (pt : Positive Q e t) :
    ∃ k a, Mark Q e k ∧ Radius Q e k a ∧ ∀ v, Ball Q e z v a → Ball Q e z v t := by
  have p := d.1.geometry.spine
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  obtain ⟨Z,rfl⟩ := l.onto z
  obtain ⟨T,rfl⟩ := l.onto t
  obtain ⟨j,a,mj,ra,small⟩ := radius_cofinal m ((lift_positive_iff l p (ae:=east p) rfl T).mpr pt)
  refine ⟨_,_,(lift_mark_iff l p (ae:=east p) rfl j).mp mj,
    (lift_radius_iff l p (ae:=east p) rfl j a).mp ra,?_⟩
  intro v c
  obtain ⟨V,rfl⟩ := l.onto v
  exact (lift_ball_iff l p (ae:=east p) rfl Z V T rz).mp
    (small ((lift_ball_iff l p (ae:=east p) rfl Z V a rz).mpr c))

theorem marked_positive (d : DualTests Q e f o) (mk : Mark Q e k)
    (rad : Radius Q e k a) : Positive Q e a := by
  have p := d.1.geometry.spine
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  obtain ⟨K,rfl⟩ := l.onto k
  obtain ⟨A,rfl⟩ := l.onto a
  exact (lift_positive_iff l p (ae:=east p) rfl A).mp
    (radius_positive m ((lift_mark_iff l p rfl K).mpr mk) ((lift_radius_iff l p rfl K A).mpr rad))

theorem constant_iff (d : DualTests Q e f o) (rz : Radial Q e z) :
    RealAxis.Compatible Q e (fun j x => U j x ∨ x=z) ↔
      RealAxis.Compatible Q e U ∧ Touches Q e U z := by
  constructor
  · intro all
    refine ⟨fun j k mj mk x y a b u v =>
      all j k mj mk x y a b (.inl u) (.inl v),?_⟩
    intro j mj x a u ra t pt no
    obtain ⟨k,b,mk,rb,small⟩ := marked_inside d rz pt
    apply all j k mj mk x z a b (.inl u) (.inr rfl) ra rb
    exact fun ⟨w,h,g⟩ => no ⟨w,h,small w g⟩
  rintro ⟨good,hit⟩ j k mj mk x y a b (ux|rfl) (uy|rfl) ra rb
  · exact good j k mj mk _ _ _ _ ux uy ra rb
  · exact hit j mj _ _ ux ra _ (marked_positive d mk rb)
  · exact fun no => hit k mk _ _ uy rb _ (marked_positive d mj ra)
      (fun ⟨w,h,g⟩ => no ⟨w,g,h⟩)
  exact fun no => no ⟨_,.inl rfl,.inl rfl⟩

theorem stationary_iff (d : DualTests Q e f o) :
    Stationary Q e ↔ RealAxis.Contact Q e := by
  constructor
  · intro test U pr good
    obtain ⟨z,rz,h⟩ := test U pr good
    exact ⟨z,rz,((constant_iff d rz).mp h).2⟩
  intro test U pr good
  obtain ⟨z,rz,h⟩ := test U pr good
  exact ⟨z,rz,(constant_iff d rz).mpr ⟨good,h⟩⟩

#print axioms marked_inside
#print axioms marked_positive
#print axioms constant_iff
#print axioms stationary_iff
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
