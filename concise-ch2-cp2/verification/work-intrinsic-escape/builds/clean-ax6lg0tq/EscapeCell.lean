import FibreEntry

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

/- Read the original row at all points compatible with a run. -/
def ReplyAt (K : X → X → X → Prop) (e : X) (U : X → X → Prop) (y a : X) :=
  ∃ z, Intersects (Links K) e U z ∧ K y z a

/- A row returns the specified cell and gives exactly one value
   whenever an admissible run is used for its other argument. -/
def Replayed (K : X → X → X → Prop) (e f y x : X) :=
  (∃ U a, PairedRun (Links K) e f U ∧ K y x a ∧ ReplyAt K e U y a) ∧
  ∀ V, PairedRun (Links K) e f V → ∃ b, ∀ c, ReplyAt K e V y c ↔ b=c

def EdgeReturn (K : X → X → X → Prop) (e f : X) :=
  let P := Links K
  ∀ x y, Radial P e x → Radial P e y → P x y →
    Replayed K e f x y ∨ Replayed K e f y x

theorem table_value (r : ReturnsAt K e f o) (x y : X) : ∃ a, K x y a := by
  obtain ⟨p,a,b,g⟩ := datum_iff.mp r.datum
  obtain ⟨v,_,h,_⟩ := dual_value p a b true x y
  exact ⟨v,(g x y v).mpr h⟩

theorem run_radial (d : DualTests Q e f o) (run : PairedRun Q e f U)
    (hit : Intersects Q e U z) : Radial Q e z := by
  have p := d.1.geometry.spine
  have m := twin_mobile (flag_tests d) (flag_twin d)
  obtain ⟨v,rfl⟩ := (flag_lift p).onto z
  obtain ⟨s,eq⟩ := run_lift d run
  have lim := (intersection_iff m s.2.1 s.2.2).mp ((eq v).mpr hit)
  exact ((flag_lift p).radial_iff (k:=east p) (.inl rfl) v).mp
    (map_end_axis m s.2.2 s.2.1 lim)

theorem row_injective (d : DualTests Q e f o) (ry : Radial Q e y) (rx : Radial Q e x)
    (rz : Radial Q e z) (xy : Q y x) (zy : Q y z) : z=x := by
  have p := d.1.geometry.spine
  have m := twin_mobile (flag_tests d) (flag_twin d)
  have l := flag_lift p
  obtain ⟨a,rfl⟩ := l.onto x
  obtain ⟨b,rfl⟩ := l.onto y
  obtain ⟨c,rfl⟩ := l.onto z
  have axis := l.radial_iff (k:=east p) (.inl rfl)
  exact congrArg Flag.point (m.panel.moves.radial_neighbor m.panel.reflection m.panel.incidence.rays
    ((axis b).mpr ry) ((axis c).mpr rz) ((axis a).mpr rx) zy xy)

theorem same_entry (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (ry : Radial (Links K) e y) (edge : Links K y x)
    (run : PairedRun (Links K) e f U) (hit : Intersects (Links K) e U z)
    (k : K y x a) (t : K y z a) : z=x := by
  have d := r.source.diagonal.tests
  obtain ⟨b,w,h,constant⟩ := (datum_links r.datum y x).mp edge
  obtain rfl := datum_functional r.datum _ _ _ _ h k
  exact row_injective d ry rx (run_radial d run hit) edge (.inl ⟨_,w,t,constant⟩)

#print axioms ReplyAt
#print axioms Replayed
#print axioms EdgeReturn
#print axioms table_value
#print axioms run_radial
#print axioms row_injective
#print axioms same_entry
end Escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
