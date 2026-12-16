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

/-- A reversed comparison has the adjoint of the original label. -/
theorem flip (law : ReturnsAt K e f o) (xy : K x y u) (yx : K y x v) :
    Adjoint (Links K) e f u v := by
  obtain ⟨p,_,_,ag⟩ := Release.geometry law
  exact compact_adjoint p ((ag _ _ _).mp xy) ((ag _ _ _).mp yx)

/-- If x and y sum to zero and multiply to one, then y cubed is x. -/
theorem turn_cube (p : Spine Q e f o) (mul : Times Q e f x y e)
    (zero : Plus Q e f x y o) : Cube Q e y x := by
  have op := Seed.moves p.incidence p.moves
  have ry := (product_axes mul).2
  obtain ⟨a,yy⟩ := p.product ry ry
  obtain ⟨b,ay⟩ := p.product (product_axis yy) ry
  have ea := p.right_dist zero mul yy (p.times_zero_left ry)
  have yb := p.right_dist ea (p.unit_left ry) ay (p.times_zero_left ry)
  obtain rfl := op.cancel p.origin (op.commute p.origin zero) yb
  have cv := p.incidence.projective_times p.moves
  exact ⟨a,(cv _ _ _).mpr yy,(cv _ _ _).mpr ay⟩

/-- The column at the recovered unit actually emits both orientations
    of every unit adjoint pair summing to zero. -/
theorem emitted (law : ReturnsAt K e f o) (adj : Adjoint (Links K) e f x y)
    (mul : Times (Links K) e f x y e) (zero : Plus (Links K) e f x y o) :
    ∃ a, K a e x ∧ K e a y := by
  obtain ⟨p,_,_,ag⟩ := Release.geometry law
  obtain ⟨a,add⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) adj.1
  have up := (p.incidence.projective_plus p.moves _ _ _).mpr add
  have h : Dual (Links K) e true a e x :=
    ⟨y,⟨a,p.unit_pair up.2.1,up⟩,turn_cube p mul zero⟩
  exact ⟨a,(ag _ _ _).mpr h,(ag _ _ _).mpr (reverse_compact p h adj)⟩

#print axioms flip
#print axioms turn_cube
#print axioms emitted
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle
