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

/- A generator is detected by one contact with its projective adjoint.
   The two endpoints have the same square. Distinctness forces their
   sum to be the origin, and the edge fixes their product at the unit. -/
theorem generator_edge (d : DualTests Q e f o) :
    Generator Q e x ↔ ∃ y, Projective.star Q e x y ∧ Q x y := by
  have p := d.1.geometry.spine
  have anc := d.1.geometry.anchor
  have c : Abelian Q e f := fun {_ _ _} h => dilation_order p anc d.2 h
  have ops := Seed.moves p.incidence p.moves
  constructor
  · intro g
    have phase := generator_phase p anc c g
    obtain ⟨y,h,_,_⟩ := id phase
    obtain ⟨_,xx⟩ := p.product h.radial h.radial
    refine ⟨y,(projective_star_iff p).mpr (adjoint_conjugate p anc h),?_⟩
    exact p.symmetric ((h.at_unit p xx).mpr
      ((anchor_edge p.incidence p.moves anc (product_axis xx)).mpr
        ⟨o,p.origin,Cartesian.phase_square p phase xx⟩))
  rintro ⟨y,star,edge⟩
  have h := (conjugate_iff p anc).mp ((projective_star_iff p).mp star)
  obtain ⟨_,xx⟩ := p.product h.radial h.radial
  obtain ⟨_,yy⟩ := p.product h.1 h.1
  obtain ⟨_,hz,z⟩ := (anchor_edge p.incidence p.moves anc (product_axis xx)).mp
    ((h.at_unit p xx).mp (p.symmetric edge))
  obtain ⟨_,hz',z'⟩ := (anchor_edge p.incidence p.moves anc (product_axis yy)).mp
    (((h.reverse p).at_unit p yy).mp edge)
  obtain rfl := p.pin hz
  obtain rfl := p.pin hz'
  obtain rfl := ops.cancel p.origin z z'
  obtain ⟨_,xy⟩ := p.product h.radial h.1
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin h.radial h.1
  rcases p.split sum.1 with zero|nz
  · obtain rfl := p.pin zero
    have eq := ops.cancel p.origin (p.left_dist sum xx xy (p.times_zero_right h.radial))
      (ops.commute p.origin z)
    exact phase_generator p anc ⟨y,h,eq ▸ xy,sum⟩
  obtain ⟨_,xs⟩ := p.product h.radial sum.1
  obtain ⟨_,ys⟩ := p.product h.1 sum.1
  have eq := ops.single p.origin (p.left_dist sum xx xy xs)
    (ops.commute p.origin (p.left_dist sum (c xy) yy ys))
  have same := p.cancel_right nz (eq ▸ xs) ys
  exact (Polar.clean p anc y (same ▸ edge)).elim

#print axioms generator_edge
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
