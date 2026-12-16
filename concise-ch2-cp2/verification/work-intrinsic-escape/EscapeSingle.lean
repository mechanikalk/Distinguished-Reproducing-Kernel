import EscapeReturn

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

namespace Escape
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- A stationary unit settles agreement whenever two answers exist.
   The proof needs neither coverage nor existence of intersections. -/
theorem at_most_one (d : DualTests Q e f o)
    (unit : ∀ z, Intersects Q e (Basis.Still Q e e) z → z=e)
    (run : PairedRun Q e f U) (a : Intersects Q e U x) (b : Intersects Q e U y) : x=y := by
  have p := d.1.geometry.spine
  have m := twin_mobile (flag_tests d) (flag_twin d)
  have l := flag_lift p
  obtain ⟨u,rfl⟩ := l.onto x
  obtain ⟨v,rfl⟩ := l.onto y
  obtain ⟨s,eq⟩ := run_lift d run
  have end1 := (intersection_iff m s.2.1 s.2.2).mp ((eq u).mpr a)
  have end2 := (intersection_iff m s.2.1 s.2.2).mp ((eq v).mpr b)
  apply congrArg Flag.point
  refine endpoint_equal m ((unit_alone_iff d).mp unit) (map_end_axis m s.2.2 s.2.1 end1)
    (map_end_axis m s.2.2 s.2.1 end2) end1 end2 ?_
  intro j mj
  obtain ⟨z,h⟩ := map_live_term s.2.2 mj
  exact ⟨z,h,h⟩

theorem partial_row (r : ReturnsAt K e f o)
    (unit : ∀ z, Intersects (Links K) e (Basis.Still (Links K) e e) z → z=e)
    (run : PairedRun (Links K) e f U) (s : ReplyAt K e U y a) (t : ReplyAt K e U y b) : a=b := by
  obtain ⟨x,h,u⟩ := s
  obtain ⟨z,g,v⟩ := t
  obtain rfl := at_most_one r.source.diagonal.tests unit run h g
  exact datum_functional r.datum _ _ _ _ u v

theorem one_contact (r : ReturnsAt K e f o) (ry : Radial (Links K) e y)
    (rx : Radial (Links K) e x) (edge : Links K y x)
    (run : PairedRun (Links K) e f U) (k : K y x a) (ans : ReplyAt K e U y a)
    (only : ∀ b, ReplyAt K e U y b → b=a) :
    ∀ z, Intersects (Links K) e (Basis.Still (Links K) e e) z → z=e := by
  obtain ⟨z,hit,t⟩ := ans
  have pin := same_entry r rx ry edge run hit k t
  refine source_one r.source.diagonal.tests run (pin ▸ hit : Intersects (Links K) e U x) ?_
  intro w h
  obtain ⟨b,u⟩ := table_value r y w
  obtain rfl := only b ⟨w,h,u⟩
  exact same_entry r rx ry edge run h k u

#print axioms at_most_one
#print axioms partial_row
#print axioms one_contact
end Escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
