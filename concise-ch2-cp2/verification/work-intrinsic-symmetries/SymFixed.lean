import SymOrder
import SymRadial
import SymFrame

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


/- No marked points in the definition. The output slot moves too. -/
def Fixed (K : X → X → X → Prop) (x : X) :=
  ∀ D, Corresponds D K K → ∀ y, D x y → x=y

theorem fixed_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) (x : X) :
    Fixed (Entries F) x ↔ Adjoint (Links (Entries F)) e f x x := by
  constructor
  · intro h
    have rx := (radial_iff_fixed F r x).mpr (fun D g _ => h D g)
    obtain ⟨y,xy⟩ := adjoint_exists r.spine rx
    obtain rfl := h _ (mirror_graph r).1 y (adjoint_motion r.spine xy)
    exact xy
  intro ax D g y dx
  rcases axis_action F r s g with keep|turn
  · exact keep ax.radial dx
  exact adjoint_unique r.spine ax (turn ax.radial dx)

theorem cell_orbit (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) (x y z : X) :
    (∃ D, Corresponds D (Entries F) (Entries F) ∧ D (F x y) z) ↔
      z=F x y ∨ z=F y x := by
  have ad := cell_adjoint F r x y
  constructor
  · rintro ⟨D,g,h⟩
    rcases axis_action F r s g with keep|turn
    · exact .inl (keep ad.radial h).symm
    exact .inr (adjoint_unique r.spine (turn ad.radial h) ad)
  rintro (rfl|rfl)
  · exact ⟨Eq,corresponds_identity _,rfl⟩
  exact ⟨_,(mirror_graph r).1,adjoint_motion r.spine ad⟩

theorem fixed_cells (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) (x y : X) :
    Fixed (Entries F) (F x y) ↔ F x y=F y x := by
  refine ⟨fun h => h _ (mirror_graph r).1 _ (adjoint_motion r.spine (cell_adjoint F r x y)),?_⟩
  intro eq D g z dz
  rcases (cell_orbit F r s x y z).mp ⟨D,g,dz⟩ with h|h
  · exact h.symm
  exact eq.trans h.symm

theorem fixed_coordinates (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) (pi : PlaneAt (Links (Entries F)) e f o i w) (a b c d : X) :
    (∃ x, FourReadings (Links (Entries F)) e f i x a b c d) ↔
      Fixed (Entries F) a ∧ Fixed (Entries F) b ∧ Fixed (Entries F) c ∧ Fixed (Entries F) d := by
  have fix := fixed_iff F r s
  apply (pi.2.2.2.2.1 a b c d).trans
  exact ⟨fun h => ⟨(fix a).mpr h.1,(fix b).mpr h.2.1,(fix c).mpr h.2.2.1,(fix d).mpr h.2.2.2⟩,
    fun h => ⟨(fix a).mp h.1,(fix b).mp h.2.1,(fix c).mp h.2.2.1,(fix d).mp h.2.2.2⟩⟩

#print axioms Fixed
#print axioms fixed_iff
#print axioms cell_orbit
#print axioms fixed_cells
#print axioms fixed_coordinates
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
