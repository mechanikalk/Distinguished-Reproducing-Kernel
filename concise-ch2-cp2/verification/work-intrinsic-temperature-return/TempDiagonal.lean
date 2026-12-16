import ReleaseReturn


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release

open NativeIncidencePlane (Power)
variable {i j : Nat} {h k l : X}

/-- The compact diagonal is a nonnegative scalar at least one. -/
theorem diagonal (law : ReturnsAt K e f o) (out : K x x d) :
    SquareValue (Links K) e f d ∧ NormBelow (Links K) e f e d ∧ ¬ Origin (Links K) d := by
  obtain ⟨p,anc,ab,ag⟩ := geometry law
  obtain ⟨_,_,pair,_⟩ := pair_value p x x
  obtain ⟨v,_,val,_,ev,_,sv⟩ := cube_above p anc ab pair
  obtain rfl := datum_functional law.datum _ _ _ _ out ((ag _ _ _).mpr val)
  refine ⟨sv,ev,?_⟩
  obtain ⟨_,sz,add⟩ := ev
  exact norm_sum_live p (unit_square p) sz p.unit add

/-- Each new diagonal output is a point whose own diagonal exceeds
    it by at least one. -/
theorem next_unit (law : ReturnsAt K e f o) (out : K a a x) (row : K x x y)
    (inc : Plus (Links K) e f x e z) : NormBelow (Links K) e f z y := by
  obtain ⟨p,anc,ab,ag⟩ := geometry law
  obtain ⟨sx,ex,_⟩ := diagonal law out
  have hx := norm_square_fixed p sx
  obtain ⟨t,xx⟩ := p.product hx.1 hx.1
  have xt := norm_mul p (unit_central ab) sx (p.unit_right hx.1) xx ex
  obtain ⟨w,b,val,add,_,bw,_⟩ := cube_above p anc ab (line_pair p hx.1 hx xx)
  have op := Seed.moves p.incidence p.moves
  have zb := (norm_add_iff p (op.commute p.origin inc) (op.commute p.origin add)).mpr xt
  have wy := datum_functional law.datum _ _ _ _ ((ag _ _ _).mpr val) row
  exact wy ▸ norm_trans p anc zb bw

theorem twice (law : ReturnsAt K e f o) (out : K a a x) (row : K x x y)
    (dbl : Plus (Links K) e f e e t) : NormBelow (Links K) e f t y := by
  obtain ⟨p,anc,_,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  obtain ⟨sx,ex,_⟩ := diagonal law out
  obtain ⟨z,inc⟩ := op.sum_exists p.origin (b:=e) (norm_square_fixed p sx).1 (.inl rfl)
  exact norm_trans p anc ((norm_add_iff p dbl (op.commute p.origin inc)).mpr ex)
    (next_unit law out row inc)

#print axioms diagonal
#print axioms next_unit
#print axioms twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
