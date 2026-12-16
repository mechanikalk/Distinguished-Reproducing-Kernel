import ReturnCalBalance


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

/-- The two measured legs can be recognized using compact cells alone.
    Only the new diagonal and the old diagonal enter the last equality. -/
theorem ca_square (r : ReturnsAt K e f o) (xx : K x x d)
    (yx : K y x t) (yy : K y y t) :
    ca_leg K o x y t ↔ Times (Links K) e f t t d := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  obtain ⟨a,hx,cd⟩ := (ag _ _ _).mp xx
  obtain ⟨b,hy,ct⟩ := (ag _ _ _).mp yy
  apply (ca_balance r yx yy hx hy).trans
  have fb := norm_square_fixed p (ca_height p anc hy)
  refine ⟨fun h => cube_product p ab h ct ct cd,?_⟩
  intro tt
  obtain ⟨_,bb⟩ := p.product fb.1 fb.1
  exact fixed_cubic p anc ab (fb.product p fb bb bb)
    (norm_square_fixed p (ca_height p anc hx)) (Range.cube_pair p ab ct ct bb tt) cd ▸ bb

theorem ca_cells (r : ReturnsAt K e f o) (xx : K x x d) :
    ca_leg K o x y t ↔ K y x t ∧ K y y t ∧ ∃ u, K t t u ∧ K d e u := by
  constructor
  · intro g
    exact ⟨g.1,g.2.1,(positive_step r xx g.2.1).mpr ((ca_square r xx g.1 g.2.1).mp g)⟩
  rintro ⟨yx,yy,h⟩
  exact (ca_square r xx yx yy).mpr ((positive_step r xx yy).mp h)

/-- The label is forced by the endpoint. Different witnesses do not
    require a separate compatibility condition. -/
theorem ca_unique (r : ReturnsAt K e f o) (a : ca_leg K o x y t)
    (b : ca_leg K o x z u) : t=u := by
  obtain ⟨d,_,xx,_⟩ := rises r x
  exact ex_positive_unique r (Temperature.diagonal r a.2.1).1 (Temperature.diagonal r b.2.1).1
    ((ca_square r xx a.1 a.2.1).mp a) ((ca_square r xx b.1 b.2.1).mp b)

theorem ca_carry (r : ReturnsAt K e f o) (m : Transport K D) (dx : D x u) (dy : D y v) :
    ca_leg K o x y t ↔ ca_leg K o u v t := by
  obtain ⟨d,_,xx,_⟩ := rises r x
  apply (ca_cells r xx).trans
  exact (and_congr (m.2.2 dy dx t) (and_congr (m.2.2 dy dy t) Iff.rfl)).trans
    (ca_cells r ((m.2.2 dx dx d).mp xx)).symm

#print axioms ca_square
#print axioms ca_cells
#print axioms ca_unique
#print axioms ca_carry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
