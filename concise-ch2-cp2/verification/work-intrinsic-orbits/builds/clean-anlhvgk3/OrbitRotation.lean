import SymEntry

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

namespace OrbitTest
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

def UnitFactor (Q : X → X → Prop) (e f b : X) :=
  ∃ k, Adjoint Q e f b k ∧ Times Q e f b k e

theorem UnitFactor.radial (h : UnitFactor Q e f b) : Radial Q e b := by
  obtain ⟨_,adj,_⟩ := h
  exact adj.radial

theorem rotation (r : ReturnsAt K e f o) (h : UnitFactor (Links K) e f b) :
    Corresponds (TurnSecond (Links K) e f b) K K ∧ Transport K (TurnSecond (Links K) e f b) := by
  have p := r.spine
  obtain ⟨_,adj,unit⟩ := h
  have t := (r.source.transport_probes _).mpr (turn_second p adj unit)
  have ge := p.row_zero (show Radial (Links K) e e from .inl rfl)
  exact ⟨(graph_iff r).mpr ⟨Transport.links t,_,_,_,ge,p.times_zero_left adj.radial,ge⟩,t⟩

/- The multiplier is read from any image of the second mark. -/
theorem rotation_mark (p : Spine Q e f o) (h : UnitFactor Q e f b) :
    TurnSecond Q e f b f y ↔ Grid Q e f o b y := by
  have gf := p.incidence.mark p.origin
  refine ⟨?_,fun gy => ⟨_,_,_,gf,p.unit_left h.radial,gy⟩⟩
  rintro ⟨_,_,_,g,m,gy⟩
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gf g (fun _ => Iff.rfl)
  exact p.incidence.rays.single m (p.unit_left h.radial) ▸ gy

theorem rotation_unique (p : Spine Q e f o) (d : Covers D) (hb : UnitFactor Q e f b)
    (hc : UnitFactor Q e f c) (db : ∀ x y, D x y → TurnSecond Q e f b x y)
    (dc : ∀ x y, D x y → TurnSecond Q e f c x y) : b=c := by
  obtain ⟨y,dy⟩ := d.1 f
  have gb := (rotation_mark p hb).mp (db f y dy)
  have gc := (rotation_mark p hc).mp (dc f y dy)
  exact (p.incidence.coords p.moves gb gc (fun _ => Iff.rfl)).2

theorem rotation_image (r : ReturnsAt K e f o) (g : Corresponds D K K) (df : D f y) :
    ∃ b, UnitFactor (Links K) e f b ∧ Grid (Links K) e f o b y := by
  have p := r.spine
  have a := r.source.diagonal.tests.1.geometry.anchor
  obtain ⟨d,de⟩ := (graph_iff r).mp g
  have n := normal_image d df (normal_axes p a).2.1
  have s := d.same de (p.bridge_pin d) df p.high
  obtain ⟨u,b,gy⟩ := p.cover y
  have hu := p.silent gy.1 (link s (flip gy.2.2.1))
  subst u
  obtain ⟨_,adj⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,bb⟩ := p.product gy.2.1 adj.1
  have ops := Seed.moves p.incidence p.moves
  have yy := pair_grid p gy gy (adjoint_zero p) adj (p.times_zero_left (zero_axis p.origin))
    bb (ops.commute p.origin (ops.plus_zero (product_axis bb) p.origin))
  exact ⟨_,⟨_,adj,pair_unique p yy (normal_pair p a n) ▸ bb⟩,gy⟩

/- Undo a rotation agreeing on f. The composite fixes both coordinate
   probes, and exact label transport fixes their radial readings. -/
theorem rotation_contains (r : ReturnsAt K e f o) (g : Corresponds D K K) (t : Transport K D)
    (df : D f v) (h : UnitFactor (Links K) e f b) (gv : Grid (Links K) e f o b v) :
    ∀ x y, D x y → TurnSecond (Links K) e f b x y := by
  have p := r.spine
  obtain ⟨m,u⟩ := rotation r h
  have c := g.chain m.swap
  have l := label_chain t (orbit_back u)
  obtain ⟨d,de⟩ := (graph_iff r).mp c
  have ff : Chain D (Reverse (TurnSecond (Links K) e f b)) f f :=
    ⟨v,df,(rotation_mark p h).mpr gv⟩
  intro x y dx
  obtain ⟨w,a,z,j,gw,zb,gy⟩ := m.1.2 y
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨da,dz⟩ := frame_coordinates p d de ff ⟨y,dx,a,z,j,gw,zb,gy⟩ gx gw
  obtain rfl := fixed_of_radial r gx.1 c l da
  obtain rfl := fixed_of_radial r gx.2.1 c l dz
  exact ⟨_,_,_,gx,zb,gy⟩

/- Covers permits subrelations of a rotation when rows have several
   representatives. The factor is nevertheless unique. -/
theorem rotation_iff (r : ReturnsAt K e f o) :
    (Corresponds D K K ∧ Transport K D) ↔ Covers D ∧
      ∃ b, UnitFactor (Links K) e f b ∧ ∀ x y, D x y → TurnSecond (Links K) e f b x y := by
  constructor
  · rintro ⟨g,t⟩
    obtain ⟨_,df⟩ := g.1.1 f
    obtain ⟨b,h,gv⟩ := rotation_image r g df
    exact ⟨g.1,b,h,rotation_contains r g t df h gv⟩
  rintro ⟨d,_,h,sub⟩
  obtain ⟨m,u⟩ := rotation r h
  exact ⟨⟨d,fun dx dy dz => m.2 (sub _ _ dx) (sub _ _ dy) (sub _ _ dz)⟩,
    ⟨d.1,d.2,fun dx dy => u.2.2 (sub _ _ dx) (sub _ _ dy)⟩⟩

#print axioms UnitFactor
#print axioms UnitFactor.radial
#print axioms rotation
#print axioms rotation_mark
#print axioms rotation_unique
#print axioms rotation_image
#print axioms rotation_contains
#print axioms rotation_iff
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
