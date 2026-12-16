import RangeReturn


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

/-- On the axis, incidence with an adjoint means the square of the
    original scalar is the additive opposite of the recovered unit. -/
theorem edge_square (p : Spine Q e f o) (anc : Anchor Q e)
    (adj : Adjoint Q e f x y) (sq : Times Q e f x x a) :
    Q x y ↔ Plus Q e f e a o := by
  have test := (pair_hit p (line_pair p adj.radial (adj.reverse p) sq)).trans
    (anchor_edge p.incidence p.moves anc (product_axis sq))
  constructor
  · intro edge
    obtain ⟨_,ho,add⟩ := test.mp edge
    exact p.pin ho ▸ add
  exact fun add => test.mpr ⟨o,p.origin,add⟩

/-- The adjoints have equal squares. Multiplying each by their sum
    yields equal products, so distinctness forces the sum to vanish. -/
theorem root (law : ReturnsAt K e f o) (adj : Adjoint (Links K) e f x y)
    (edge : Links K x y) : Times (Links K) e f x y e ∧ Plus (Links K) e f x y o := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨a,xx⟩ := p.product adj.radial adj.radial
  obtain ⟨b,yy⟩ := p.product adj.1 adj.1
  have ea := (edge_square p anc adj xx).mp edge
  have eb := (edge_square p anc (adj.reverse p) yy).mp (p.symmetric edge)
  obtain rfl := ops.cancel p.origin ea eb
  obtain ⟨_,xy⟩ := p.product adj.radial adj.1
  obtain ⟨s,add⟩ := ops.sum_exists p.origin adj.radial adj.1
  rcases p.split add.1 with zero|nz
  · have so := p.pin zero
    subst s
    have ae := p.left_dist add xx xy (p.times_zero_right adj.radial)
    exact ⟨ops.cancel p.origin ae (ops.commute p.origin ea) ▸ xy,add⟩
  obtain ⟨_,xs⟩ := p.product adj.radial add.1
  obtain ⟨_,ys⟩ := p.product adj.1 add.1
  have eq := ops.single p.origin (p.left_dist add xx xy xs)
    (ops.commute p.origin (p.left_dist add (ab xy) yy ys))
  have same := p.cancel_right nz (eq ▸ xs) ys
  exact (Polar.clean p anc y (same ▸ edge)).elim

theorem orthogonal (law : ReturnsAt K e f o) (adj : Adjoint (Links K) e f x y)
    (mul : Times (Links K) e f x y e) (zero : Plus (Links K) e f x y o) :
    Links K x y := by
  obtain ⟨p,anc,_⟩ := Release.geometry law
  obtain ⟨_,xx⟩ := p.product adj.radial adj.radial
  exact (edge_square p anc adj xx).mpr ((Seed.moves p.incidence p.moves).commute p.origin
    (p.left_dist zero xx mul (p.times_zero_right adj.radial)))

#print axioms edge_square
#print axioms root
#print axioms orthogonal

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle
