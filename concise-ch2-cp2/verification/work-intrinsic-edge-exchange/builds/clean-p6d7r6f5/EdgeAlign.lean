import EdgeInput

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

namespace EdgeTest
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

/- Conjugating a paired orbit by an orientation moves its coverage
   to any live direction. No exchange of the two marks is needed. -/
theorem cover_at (g : AxisCover K e o) (a : Orient K e) (ho : Origin (Links K) o)
    (pin : ∀ x, Origin (Links K) x → x=o) (nf : ¬ Origin (Links K) f) :
    AxisCover K f o := by
  intro x ax
  obtain ⟨u,⟨_,t,fu⟩,r⟩ := a f
  have d := Transport.links t
  obtain ⟨v,xv⟩ := t.1 x
  rcases g u r with h|⟨_,_,m,b⟩
  · exact (nf ((d.origin fu).mpr (h.symm ▸ ho))).elim
  rcases g v (total_on_axis m b (four_aligned d fu xv ax)) with h|p
  · exact .inl (pin x ((d.origin xv).mpr (h.symm ▸ ho)))
  exact .inr (total_orbit_transfer t fu xv ⟨_,_,m,b⟩ p)

#print axioms cover_at

end EdgeTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
