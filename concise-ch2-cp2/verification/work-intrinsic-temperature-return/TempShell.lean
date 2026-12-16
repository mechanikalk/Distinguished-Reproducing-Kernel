import TempCooling
import TempSpread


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

/-- The paper's shell polynomial, without exponentials. With h the
    compact form on the diagonal it reads c=h² and c+g=d=h³. -/
def Shell (K : X → X → X → Prop) (e f x d g : X) :=
  K x x d ∧ ∃ h c, Projective.form (Links K) e true x x h ∧
    Times (Links K) e f h h c ∧ Plus (Links K) e f c g d

variable {g g' : X}

theorem shell_unique (law : ReturnsAt K e f o)
    (sg : Shell K e f x d g) (sg' : Shell K e f x d g') : g=g' := by
  have p := (geometry law).1
  obtain ⟨_,a,c,⟨n,pair,inc⟩,aa,add⟩ := sg
  obtain ⟨_,b,t,⟨m,other,up⟩,bb,sum⟩ := sg'
  obtain rfl := pair_unique p pair other
  have cv := p.incidence.projective_plus p.moves
  obtain rfl := p.incidence.single p.moves ((cv _ _ _).mp inc) ((cv _ _ _).mp up)
  obtain rfl := p.incidence.rays.single aa bb
  exact (Seed.moves p.incidence p.moves).cancel p.origin add sum

theorem shell (law : ReturnsAt K e f o) (row : K x x d) :
    ∃ g, Shell K e f x d g ∧ SquareValue (Links K) e f g ∧ NormBelow (Links K) e f g d ∧
      ∃ q t w, Projective.metric (Links K) e true o x q t ∧ Plus (Links K) e f q t e ∧
        Weight K e f x 1 w ∧ Times (Links K) e f g w q ∧
        ∀ a, K a a x → ∀ h, Plus (Links K) e f g g h → NormBelow (Links K) e f d h := by
  obtain ⟨p,_,ab,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  obtain ⟨q,t,n,h,c,b,w,g,metric,qt,sq,st,_,_,pair,inc,_,_,hh,_,_,_,dw,cg,gw,cw⟩ :=
    saturation law row
  have wt := (at_ceiling law row).mpr dw
  obtain ⟨sw,nw⟩ := positive law wt
  have sg := square_remove p (unit_central ab) sw nw (ab gw) sq
  have sc := square_remove p (unit_central ab) sw nw (ab cw) st
  refine ⟨g,⟨row,h,c,⟨n,pair,(p.incidence.projective_plus p.moves _ _ _).mpr inc⟩,hh,cg⟩,
    sg,⟨c,sc,op.commute p.origin cg⟩,q,t,w,metric,qt,wt,gw,?_⟩
  intro a out u gg
  have le := (norm_mul_iff p (unit_central ab) sw nw (ab cw) (ab gw)).mp
    (returned_half law out metric)
  exact (norm_add_iff p (op.commute p.origin cg) gg).mpr le

theorem shell_bounds (law : ReturnsAt K e f o) (out : K a a x) (given : Shell K e f x d g) :
    SquareValue (Links K) e f g ∧ NormBelow (Links K) e f g d ∧
      ∃ h, Plus (Links K) e f g g h ∧ NormBelow (Links K) e f d h := by
  obtain ⟨_,s,sg,le,_,_,_,_,_,_,_,cap⟩ := shell law given.1
  obtain rfl := shell_unique law given s
  have p := (geometry law).1
  have rg := (norm_square_fixed p sg).1
  obtain ⟨_,dbl⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rg rg
  exact ⟨sg,le,_,dbl,cap a out _ dbl⟩

#print axioms Shell
#print axioms shell_unique
#print axioms shell
#print axioms shell_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
