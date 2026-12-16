import BinaryEntry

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

namespace Contact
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

/- The second iterate sends e to its radial neighbour y, so it
   must send y back to e. Its axial multiplier squares to the unit. -/
theorem dichotomy (p : Spine Q e f o) (d : Bridge Q Q D)
    (ray : ∀ {a b}, D a b → Radial Q a b) (ei : D e i) (iy : D i y) (edge : Q e y) :
    Q e e ∨ Anchor Q e := by
  have m := phase_parallel p d ray
  have fix := p.bridge_pin d
  have n := parallel_join m (parallel_reverse m)
  have ry := p.parallel_axis n ⟨o,fix,fix⟩ (.inl rfl) (v:=y) ⟨i,ei,iy⟩
  obtain ⟨u,yu⟩ := d.left y
  obtain ⟨z,uz⟩ := d.left u
  have rz := p.parallel_axis n ⟨o,fix,fix⟩ ry (v:=z) ⟨u,yu,uz⟩
  have yz := (d.edge iy uz).mp ((d.edge ei yu).mp edge)
  have ze := ContactsTest.print_neighbour p rz (.inl rfl) (p.symmetric yz) edge
  subst z
  have square := p.parallel_product n ⟨o,fix,fix⟩ ⟨i,ei,iy⟩ ry (v:=e) ⟨u,yu,uz⟩
  rcases square_choices p square with eq|turn
  · exact .inl (eq ▸ edge)
  exact .inr ⟨o,y,p.origin,ry,negate_reverse p ((half_iff p e y).mp turn),p.symmetric edge⟩

#print axioms dichotomy

end Contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
