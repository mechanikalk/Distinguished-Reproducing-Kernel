import ReturnNormFixed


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

/-- Two applications of the fixed-scalar test give the represented
    square root of 1+a²+b². The first root is nonzero, so dividing
    b by that root always stays in the fixed scalars. -/
theorem nr_plane (r : ReturnsAt K e f o)
    (test : ∀ x, nr_reversal K x → ¬ Origin (Links K) x → nr_meet K e x)
    (ph : AxialPhase (Links K) e f o i)
    (fa : Adjoint (Links K) e f a a) (fb : Adjoint (Links K) e f b b)
    (aa : Times (Links K) e f a a u) (bb : Times (Links K) e f b b v)
    (sum : Plus (Links K) e f u v w) (ew : Plus (Links K) e f e w t) :
    ∃ z, SquareValue (Links K) e f z ∧ Times (Links K) e f z z t := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨s,eu⟩ := op.sum_exists p.origin re (product_axis aa)
  obtain ⟨h,sh,hh⟩ := nr_fixed r test ph fa aa eu
  have ns := norm_sum_live p (unit_square p) ⟨_,_,fa,aa⟩ p.unit eu
  have nh := Temperature.live_right p hh ns
  have fh := norm_square_fixed p sh
  obtain ⟨c,rc,ch,_⟩ := p.divide_right fh.1 nh fb.1
  have fc := nr_fixed_div p ab fh fb nh (ab ch)
  obtain ⟨_,cc⟩ := p.product rc rc
  obtain ⟨_,add⟩ := op.sum_exists p.origin re (product_axis cc)
  obtain ⟨k,sk,kk⟩ := nr_fixed r test ph fc cc add
  have product := product_rectangle p ab hh cc (ab ch) (ab ch) bb
  obtain ⟨_,mul⟩ := p.product eu.1 add.1
  have eq := p.plus_assoc eu sum (p.left_dist add (p.unit_right eu.1) product mul) ew
  obtain ⟨_,hk⟩ := p.product fh.1 (product_axes kk).1
  exact ⟨_,square_product p (unit_central ab) sh sk hk,
    product_rectangle p ab hk hk hh kk (eq ▸ mul)⟩

theorem nr_global (r : ReturnsAt K e f o)
    (test : ∀ x, nr_reversal K x → ¬ Origin (Links K) x → nr_meet K e x)
    (ph : AxialPhase (Links K) e f o i) :
    ∀ x, ∃ w, Temperature.Response K e f x 3 2 w := by
  apply (ordered_heat_axis r).mp
  intro x rx
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨a,b,cart⟩ := cartesian_exists p ab ph rx
  obtain ⟨_,_,norm,_⟩ := cart.norm_value p
  obtain ⟨_,adj,mul⟩ := cart.norm p ab ph norm
  obtain ⟨_,_,aa,bb,sum⟩ := norm
  obtain ⟨_,ew⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (a:=e) (.inl rfl) sum.1
  exact (ordered_heat_point r (line_pair p rx adj mul) ew).mpr
    (nr_plane r test ph cart.realPart cart.imagPart aa bb sum ew)

#print axioms nr_plane
#print axioms nr_global
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
