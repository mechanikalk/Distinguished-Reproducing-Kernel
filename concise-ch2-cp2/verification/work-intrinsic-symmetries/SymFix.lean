import SymFixBall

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

namespace SymmetryTest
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

theorem fixed_image (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (d : Bridge (Links (Entries F)) (Links (Entries F)) D) (de : D e e)
    (gi : Generator (Links (Entries F)) e i) (di : D i i)
    (t : RankTest.Readout F e o U) (one : ∀ b, Left (Entries F) e U o e b ↔ b=a)
    (ra : Radial (Links (Entries F)) e a) (da : D a b) : b=a := by
  have p := r.spine
  have live := (one a).mpr rfl
  have na := (survives_unit r live).1
  have hit := (unit_at r ra na).mp live
  obtain ⟨⟨x,loop,pr⟩,_⟩ := t
  have gx := (loop_iff F r x e).mp loop
  have dx := bridge_generators r.source.diagonal.tests d de gi di gx
  have meet := bridge_intersects p d de dx (cell_adjoint F r x e).radial pr da hit
  have rb := push_radial p d de da ra
  exact (one b).mp ((unit_at r rb (fun z => na ((d.origin da).mpr z))).mpr meet)

/- The surviving image may be the partner of the requested point.
   Its sole axial neighbour is then fixed as well. -/
theorem fixed_axis (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) (d : Bridge (Links (Entries F)) (Links (Entries F)) D)
    (de : D e e) (g : Generator (Links (Entries F)) e i) (di : D i i) :
    ∀ {x y}, Radial (Links (Entries F)) e x → D x y → x=y := by
  intro x y rx dx
  have p := r.spine
  rcases p.split rx with z|nz
  · exact (p.pin z).trans (p.pin ((d.origin dx).mp z)).symm
  obtain ⟨v,rv,t⟩ := Marks.total r.source.diagonal.tests rx
  have edge := t.resolve_right (fun pair => nz pair.1)
  obtain ⟨U,a,h,pair,one⟩ := s x v rx rv ((zero_cell F r x v).mpr edge)
  rcases pair with rfl|rfl
  · exact (fixed_image F r d de g di h one rx dx).symm
  obtain ⟨w,dw⟩ := d.left a
  obtain rfl := fixed_image F r d de g di h one rv dw
  exact print_neighbour p rx (push_radial p d de dx rx) edge ((d.edge dx dw).mp edge)

#print axioms fixed_image
#print axioms fixed_axis
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
