import OrderedHeatRatio

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw PolarThermal Release Temperature
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

/-- A response supplies a represented root of the diagonal entry.
    The reciprocal equation gives a root of its cube first. -/
theorem ordered_heat_diagonal (r : ReturnsAt K e f o)
    (cell : K x x d) (resp : Temperature.Response K e f x 3 2 w) :
    ∃ b, SquareValue (Links K) e f b ∧ Times (Links K) e f b b d := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨sd,_,nd⟩ := Temperature.diagonal r cell
  obtain ⟨sw,_,_,_,xx,⟨_,⟨_,⟨_,⟨_,rfl⟩,ed⟩,dd⟩,cu⟩,⟨_,⟨_,⟨_,rfl⟩,ew⟩,ww⟩,inv⟩ := resp
  obtain rfl := datum_functional r.datum _ _ _ _ xx cell
  obtain rfl := p.incidence.rays.single ed (p.unit_left (norm_square_fixed p sd).1)
  obtain rfl := p.incidence.rays.single ew (p.unit_left (norm_square_fixed p sw).1)
  obtain ⟨_,st,tt⟩ := ordered_heat_ratio p ab inv (Temperature.live_right p inv p.unit)
    (unit_square p) (p.unit_left (.inl rfl)) sw ww
  exact ordered_heat_cube p ab sd nd dd cu st tt

/-- For an arbitrary point the response at one third is equivalent
    to a represented root of 1 plus its recovered diagonal pairing. -/
theorem ordered_heat_point (r : ReturnsAt K e f o)
    (xx : Projective.pairing (Links K) e x x u) (add : Plus (Links K) e f e u a) :
    (∃ w, Temperature.Response K e f x 3 2 w) ↔
    ∃ b, SquareValue (Links K) e f b ∧ Times (Links K) e f b b a := by
  constructor
  · rintro ⟨_,resp⟩
    obtain ⟨p,anc,ab,_⟩ := geometry r
    have su := diagonal_square p anc xx
    have sa := square_sum p anc (unit_square p) su add
    have na := norm_sum_live p (unit_square p) su p.unit add
    obtain ⟨_,_,cell,_⟩ := rises r x
    obtain ⟨_,st,tt⟩ := ordered_heat_diagonal r cell resp
    obtain ⟨_,aa,cu⟩ := Range.returned_form r cell
      (show Projective.form (Links K) e true x x a from
        ⟨u,xx,(p.incidence.projective_plus p.moves _ _ _).mpr add⟩)
    have mul := p.incidence.projective_times p.moves
    exact ordered_heat_cube p ab sa na ((mul _ _ _).mp aa) ((mul _ _ _).mp cu) st tt
  rintro ⟨_,sb,bb⟩
  exact polar_thermal_make r xx add sb bb

/-- An equivalent local test uses only the diagonal of the ternary
    table and its represented square root. -/
theorem ordered_heat_cell (r : ReturnsAt K e f o) (cell : K x x d) :
    (∃ w, Temperature.Response K e f x 3 2 w) ↔
    ∃ b, SquareValue (Links K) e f b ∧ Times (Links K) e f b b d := by
  constructor
  · rintro ⟨w,resp⟩
    exact ordered_heat_diagonal r cell resp
  rintro ⟨t,st,tt⟩
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨u,ru,xx,_⟩ := pair_value p x x
  obtain ⟨a,add⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (a:=e) (.inl rfl) ru
  have su := diagonal_square p anc xx
  have sa := square_sum p anc (unit_square p) su add
  have na := norm_sum_live p (unit_square p) su p.unit add
  obtain ⟨_,aa,cu⟩ := Range.returned_form r cell
    (show Projective.form (Links K) e true x x a from
      ⟨u,xx,(p.incidence.projective_plus p.moves _ _ _).mpr add⟩)
  have mul := p.incidence.projective_times p.moves
  exact (ordered_heat_point r xx add).mpr
    (ordered_heat_cube p ab sa na ((mul _ _ _).mp aa) ((mul _ _ _).mp cu) st tt)

#print axioms ordered_heat_diagonal
#print axioms ordered_heat_point
#print axioms ordered_heat_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
