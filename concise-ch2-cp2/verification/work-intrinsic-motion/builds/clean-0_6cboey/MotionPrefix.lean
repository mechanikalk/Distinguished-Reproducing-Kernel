import ReflectEntry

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

/- Each prefix admits an actual sample as a common point. The motion
   realizing that sample may depend on k. All estimates are made on
   flags, then projected to the original marked ray. -/
def Fits (Q : X → X → Prop) (e : X) (U : X → X → Prop) (x j : X) :=
  ∀ u, U j u → ∃ a v, Continuity.Radius Q e j a ∧
    Flow.Ball Q e u v a ∧ Flow.Ball Q e v x a

theorem finite_fit (d : DualTests Q e f o) (run : AxisRun Q e U) (mk : Mark Q e k) :
    ∃ x, Radial Q e x ∧ U k x ∧ ∀ j, Mark Q e j → Flow.Later Q e j k → Fits Q e U x j := by
  have p := d.1.geometry.spine
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  obtain ⟨src,_⟩ := run_lift d ((axis_run d).mp run)
  have mark := lift_mark_iff l p (ae:=east p) rfl
  have axis := l.radial_iff (k:=east p) (.inl rfl)
  obtain ⟨h,rfl⟩ := l.onto k
  have mh := (mark h).mpr mk
  obtain ⟨z,hz⟩ := map_live_term src.2.2 mh
  refine ⟨z.point,(axis z).mp (map_sample_axis m src.2.1 mh hz),hz,?_⟩
  intro j mj jk u hu
  obtain ⟨i,rfl⟩ := l.onto j
  obtain ⟨v,rfl⟩ := l.onto u
  have mi := (mark i).mpr mj
  have ih := (lift_later_iff l p (ae:=east p) rfl i h).mpr jk
  obtain ⟨a,ra,_⟩ := radius_exists m mi
  have ru := (axis v).mp (map_sample_axis m src.2.1 mi (x:=v) hu)
  have ball := radius_fast m src.2.1 mi ra mi mh (now m mi) ih (x:=v) hu hz
  exact ⟨a.point,z.point,(lift_radius_iff l p (ae:=east p) rfl i a).mp ra,
    (lift_ball_iff l p (ae:=east p) rfl v z a ru).mp ball,.inl rfl⟩

theorem finite_motion (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U)
    (mk : Mark (Links K) e k) :
    ∃ M N s x, LinkedPair K M N ∧ (s=e ∨ s=o) ∧ M s x ∧ U k x ∧
      ∀ j, Mark (Links K) e j → Flow.Later (Links K) e j k → Fits (Links K) e U x j := by
  obtain ⟨x,rx,hx,fit⟩ := finite_fit r.source.diagonal.tests run mk
  rcases (datum_axis_orbit r.datum).1 x ((r.spine.aligned_axis x).mpr rx) with
    rfl|⟨M,N,pair,hit⟩
  · have line : LineMotion (Links K) Eq :=
      ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,fun h _ => h ▸ Iff.rfl⟩
    have pair : LinkedPair K Eq Eq := by
      refine ⟨line,line,?_⟩
      rintro _ _ _ _ rfl rfl _
      exact ⟨Iff.rfl,Iff.rfl⟩
    exact ⟨_,_,_,_,pair,.inr rfl,rfl,hx,fit⟩
  exact ⟨M,N,e,x,pair,.inl rfl,hit,hx,fit⟩

#print axioms Fits
#print axioms finite_fit
#print axioms finite_motion
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

