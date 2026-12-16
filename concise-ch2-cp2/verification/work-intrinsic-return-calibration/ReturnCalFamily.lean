import ReturnCalLabel
import ReturnCalRadius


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

/-- A response at a live point on the reference axis constructs a
    circle of solutions. The second coordinate has a nonzero norm.
    No assumption on the number of points on that circle is needed. -/
theorem ca_family (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (nx : ¬ Origin (Links K) x) (heat : ∃ w, Temperature.Response K e f x 3 2 w) :
    let Q := Links K
    ∃ a k t, Radial Q e a ∧ SquareValue Q e f k ∧ ¬ Origin Q k ∧
      ∀ y c d, Grid Q e f a c y → Adjoint Q e f c d → Times Q e f c d k →
        ca_leg K o x y t := by
  intro Q
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨z,xf⟩ := adjoint_exists p rx
  obtain ⟨n,xz⟩ := p.product rx xf.1
  have sn : SquareValue Q e f n := ⟨x,z,xf,xz⟩
  have xx := line_pair p rx xf xz
  obtain ⟨h,en⟩ := op.sum_exists p.origin re (product_axis xz)
  obtain ⟨b,sb,bb⟩ := (ordered_heat_point r xx en).mp heat
  have live := norm_sum_live p (unit_square p) sn p.unit en
  have nb := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr bb) live).1
  have rb := (product_axes bb).1
  have b2 : Power Q e f b 2 h := ⟨b,⟨e,⟨rb,rfl⟩,p.unit_left rb⟩,bb⟩
  have e2 : Power Q e f e 2 e := ⟨e,⟨e,⟨re,rfl⟩,p.unit_left re⟩,p.unit_left re⟩
  obtain ⟨m,sm,em⟩ := Range.power_order_reflect p anc ab (unit_square p) sb nb
    (Nat.le.step (Nat.le.refl)) e2 b2 ⟨n,sn,en⟩
  obtain ⟨a,u,l,k,au,az,al,sk,nk,lk⟩ := ca_radius p ab en em bb sm sb nx xf xz
  obtain ⟨t,ct⟩ := dc_cube p rb
  refine ⟨a,k,t,au.radial,sk,nk,?_⟩
  intro y c d gy cd prod
  have add := p.incidence.projective_plus p.moves
  have yx := pair_grid p gy (p.row_zero rx) xf (adjoint_zero p)
    az (p.times_zero_right cd.radial) (op.plus_zero lk.1 p.origin)
  have yy := pair_grid p gy gy au cd al prod lk
  have hy : Projective.form Q e true y y b := ⟨m,yy,(add _ _ _).mpr em⟩
  have hx : Projective.form Q e true x x h := ⟨n,xx,(add _ _ _).mpr en⟩
  exact (ca_balance r ((ag _ _ _).mpr ⟨b,⟨m,yx,(add _ _ _).mpr em⟩,ct⟩)
    ((ag _ _ _).mpr ⟨b,hy,ct⟩) hx hy).mpr bb

#print axioms ca_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
