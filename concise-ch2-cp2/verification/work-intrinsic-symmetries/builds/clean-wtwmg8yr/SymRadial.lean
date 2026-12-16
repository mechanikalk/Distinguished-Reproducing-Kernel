import SymAction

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

/- The fixed labels and the moving point arguments can be tested on
   the same graph. Measuring against the unit reads off a radial point. -/
theorem fixed_of_radial (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (g : Corresponds D K K) (t : Transport K D) (dx : D x y) : x=y := by
  have p := r.spine
  obtain ⟨d,de⟩ := (graph_iff r).mp g
  have ry := push_radial p d de dx rx
  have h := (r.source.transport_probes D).mp t
  exact (probe_equal p (p.unit_pair rx) (p.unit_pair ry)).mp (h.2.2 dx de)

/- The single reflection (a,b) ↦ (a,−b) suffices for the converse.
   Equality of the two rows forces b+b=0. The strip law then recovers
   the point itself from a. -/
theorem radial_of_fixed (r : ReturnsAt K e f o)
    (h : ∀ D, Corresponds D K K → Transport K D → ∀ y, D x y → x = y) :
    Radial (Links K) e x := by
  have p := r.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨b,neg⟩ := ops.solve p.origin re (zero_axis p.origin)
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  obtain ⟨_,adj⟩ := adjoint_exists p rb
  obtain ⟨_,bb⟩ := p.product rb adj.1
  have eq := negate_factors p neg neg (adjoint_unit p) adj (p.unit_left re) bb
  have turn := turn_second p adj (eq.symm ▸ bb)
  have t := (r.source.transport_probes _).mpr turn
  have ge := p.row_zero re
  have de : TurnSecond (Links K) e f b e e := ⟨_,_,_,ge,p.times_zero_left rb,ge⟩
  have g := (graph_iff r).mpr ⟨Transport.links t,de⟩
  obtain ⟨a,c,gx⟩ := p.cover x
  obtain ⟨z,cz⟩ := p.product gx.2.1 rb
  obtain ⟨y,gy⟩ := p.incidence.make p.moves gx.1 (product_axis cz)
  obtain rfl := h _ g t y ⟨_,_,_,gx,cz,gy⟩
  obtain rfl := (p.incidence.coords p.moves gx gy (fun _ => Iff.rfl)).2
  have cc := p.left_dist neg (p.unit_right gx.2.1) cz (p.times_zero_right gx.2.1)
  obtain rfl := p.pin (p.double_zero ⟨_,p.origin,cc⟩)
  obtain rfl := p.incidence.strip _ _ _ p.origin gx
  exact gx.1

theorem radial_iff_fixed (F : X → X → X) (r : ReturnsAt (Entries F) e f o) (x : X) :
    Radial (Links (Entries F)) e x ↔
      ∀ D, Corresponds D (Entries F) (Entries F) → Transport (Entries F) D → ∀ y, D x y → x = y :=
  ⟨fun rx _ g t _ dx => fixed_of_radial r rx g t dx, radial_of_fixed r⟩

#print axioms fixed_of_radial
#print axioms radial_of_fixed
#print axioms radial_iff_fixed
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
