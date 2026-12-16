import BinaryInput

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

namespace Binary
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

open Common (Restrict)

/- The repeat of a ray-preserving incidence symmetry is only tested
   for contact with the starting point. No turn angle is specified. -/
theorem second (p : Spine Q e f o) (a : Anchor Q e) (r : Radial Q e y) :
    Q e y ↔ HalfTurn Q e y := by
  obtain ⟨_,t,ho,rt,s,b⟩ := a
  obtain rfl := p.pin ho
  have n := negate_reverse p s
  constructor
  · intro edge
    have u := ContactsTest.print_neighbour p rt r b (p.symmetric edge)
    exact u ▸ (half_iff p _ _).mpr n
  intro ht
  have add := p.incidence.projective_plus p.moves
  have u := (Seed.moves p.incidence p.moves).cancel p.origin
    ((add _ _ _).mp ⟨.inl rfl,rt,zero_axis p.origin,n⟩) (half_plus p (.inl rfl) ht)
  exact u ▸ p.symmetric b

theorem phase (plane : PlaneTests Q e f o) :
    (∃ D y, Bridge Q Q D ∧ (∀ {a b}, D a b → Radial Q a b) ∧ D e i ∧ D i y ∧ Q e y)
      ↔ PhaseImage Q e i := by
  have p := plane.geometry.spine
  have step {D : X → X → Prop} {y : X} (d : Bridge Q Q D)
      (ray : ∀ {a b}, D a b → Radial Q a b) (ei : D e i) (iy : D i y) :=
    second p plane.geometry.anchor
      (p.parallel_axis (phase_parallel p d ray) (p.bridge_pin d) (ray ei) iy)
  constructor
  · rintro ⟨D,y,d,ray,ei,iy,edge⟩
    exact ⟨D,d,ray,ei,y,iy,(step d ray ei iy).mp edge⟩
  rintro ⟨D,d,ray,ei,y,iy,ht⟩
  exact ⟨D,y,d,ray,ei,iy,(step d ray ei iy).mpr ht⟩

#print axioms second
#print axioms phase

end Binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
