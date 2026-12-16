import ReturnContactMeasure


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

/-- The opposite of the unit commutes with every scalar. -/
theorem rs_minus (p : Spine Q e f o) (neg : Plus Q e f e a o) : ScalarCentre Q e f a := by
  intro b u ab
  obtain ⟨ra,rb⟩ := product_axes ab
  obtain ⟨v,ba⟩ := p.product rb ra
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin
    (p.right_dist neg (p.unit_left rb) ab (p.times_zero_left rb))
    (p.left_dist neg (p.unit_right rb) ba (p.times_zero_right rb))
  exact eq.symm ▸ ba

/-- A square transported on opposite sides by adjoint factors
    is again a square. No centrality of the norm is used. -/
theorem rs_sandwich (p : Spine Q e f o) (a : Adjoint Q e f i j)
    (sq : SquareValue Q e f b) (ib : Times Q e f i b u) (uj : Times Q e f u j v) :
    SquareValue Q e f v := by
  obtain ⟨x,t,h,xt⟩ := sq
  obtain ⟨m,ix⟩ := p.product a.radial h.radial
  obtain ⟨n,tj⟩ := p.product h.1 a.1
  exact ⟨m,n,a.product p h ix tj,mul_chain p (p.associate ix xt ib) tj uj⟩

/-- A live square cannot intertwine a quarter-turn with its reverse.
    Otherwise two squares would sum to zero. -/
theorem rs_square_block (p : Spine Q e f o) (a : Adjoint Q e f i j)
    (ij : Times Q e f i j e) (neg : Plus Q e f i j o)
    (sq : SquareValue Q e f b) (nb : ¬ Origin Q b)
    (ib : Times Q e f i b u) (bj : Times Q e f b j u) : False := by
  have rb := (product_axes bj).1
  obtain ⟨v,uj⟩ := p.product (product_axis ib) a.1
  obtain ⟨t,bi⟩ := p.product rb a.radial
  have add := p.left_dist neg bi bj (p.times_zero_right rb)
  have tj := p.associate bi ij (p.unit_right rb)
  exact norm_sum_live p sq (rs_sandwich p a sq ib uj) nb
    (p.right_dist add tj uj (p.times_zero_left a.1)) p.origin

#print axioms rs_minus
#print axioms rs_sandwich
#print axioms rs_square_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
