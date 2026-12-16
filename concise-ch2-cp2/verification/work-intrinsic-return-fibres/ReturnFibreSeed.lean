import ReturnFibreOptimum


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- At the point with coordinates (2,2), the diagonal pairing is 4+4.
    Its compact height is 3². Orientation moves this live witness onto
    the reference axis while preserving its returned cell. -/
theorem fr_seed (r : ReturnsAt K e f o) :
    ∃ x, Radial (Links K) e x ∧ ¬ Origin (Links K) x ∧
      ∃ w, Temperature.Response K e f x 3 2 w := by
  obtain ⟨p,anc,_,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨a,two⟩ := op.sum_exists p.origin re re
  obtain ⟨b,three⟩ := op.sum_exists p.origin re two.1
  have sa := square_sum p anc (unit_square p) (unit_square p) two
  have sb := square_sum p anc (unit_square p) sa three
  have na := norm_sum_live p (unit_square p) (unit_square p) p.unit two
  obtain ⟨c,aa⟩ := p.product two.1 two.1
  obtain ⟨d,ab⟩ := p.product two.1 three.1
  obtain ⟨t,bb⟩ := p.product three.1 three.1
  have four := p.left_dist two (p.unit_right two.1) (p.unit_right two.1) aa
  have six := p.left_dist three (p.unit_right two.1) aa ab
  have nine := p.right_dist three (p.unit_left three.1) ab bb
  obtain ⟨u,eight⟩ := op.sum_exists p.origin four.1 four.1
  have inc := add_chain p three (add_chain p four six eight) nine
  obtain ⟨x,g⟩ := p.incidence.make p.moves two.1 two.1
  have fa := norm_square_fixed p sa
  have xx := pair_grid p g g fa fa aa aa eight
  have sc : SquareValue (Links K) e f c := ⟨a,a,fa,aa⟩
  have nu := norm_sum_live p sc sc (p.product_nonzero na na aa) eight
  have nx : ¬ Origin (Links K) x := by
    intro ox
    have xo := p.pin ox
    subst x
    exact nu ((pair_unique p (pair_zero_left p o) xx) ▸ p.origin)
  have heat := (ordered_heat_point r xx inc).mpr ⟨b,sb,bb⟩
  obtain ⟨y,D,move,xy,dir⟩ := r.rawOrient x
  have motion := (r.coupled_iff D).mp move
  obtain ⟨j,_,cell,_⟩ := rises r x
  have target := (motion.2.2 xy xy j).mp cell
  exact ⟨y,(p.aligned_axis y).mp dir,fun oy => nx (((Transport.links motion).origin xy).mpr oy),
    (ordered_heat_cell r target).mpr ((ordered_heat_cell r cell).mp heat)⟩

#print axioms fr_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
