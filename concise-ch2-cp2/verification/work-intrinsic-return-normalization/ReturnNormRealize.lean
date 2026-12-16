import ReturnNormRadius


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

/-- Every orientation can be recovered from one response away from
    the origin. The free input u is any represented magnitude with
    a different reciprocal v. -/
theorem nr_realize (r : ReturnsAt K e f o) (ph : AxialPhase (Links K) e f o i)
    (su : SquareValue (Links K) e f u)
    (uv : Times (Links K) e f u v e) (neq : u≠v) :
    let Q := Links K
    ∃ x y m d b, Times Q e f i u x ∧ K x y o ∧ Times Q e f x y e ∧
      Plus Q e f m d x ∧ Plus Q e f y d m ∧ ¬ Origin Q m ∧
      SquareValue Q e f b ∧ Times Q e f i b d ∧
      ∃ w, Temperature.Response K e f m 3 2 w := by
  intro Q
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨j,ij,unit,sign⟩ := id ph
  have ni := Temperature.live_right p (ab unit) p.unit
  have sv := square_inverse p (unit_central ab) su uv
  have fv := norm_square_fixed p sv
  obtain ⟨x,iu⟩ := p.product ij.radial (product_axes uv).1
  obtain ⟨y,jv⟩ := p.product ij.1 fv.1
  obtain ⟨z,iv⟩ := p.product ij.radial fv.1
  have inv := product_rectangle p ab iu jv unit uv (p.unit_left (.inl rfl))
  have yz := p.right_dist (op.commute p.origin sign) jv iv (p.times_zero_left fv.1)
  have hit := PolarThermal.polar_thermal_flip r inv
    ((ij.reverse p).product p fv jv (ab iv)) yz
  obtain ⟨m,d,mx,ym⟩ := nr_midpoint p (product_axis iu) (product_axis jv)
  have nm : ¬ Origin Q m := by
    intro zero
    obtain rfl := p.pin zero
    have dz := op.cancel p.origin ym yz
    have dx := op.single p.origin (op.commute p.origin mx)
      (op.plus_zero ((p.incidence.projective_plus p.moves _ _ _).mpr mx).2.1 p.origin)
    exact neq (p.cancel_right ni (ab iu) ((dx.trans dz).symm ▸ ab iv))
  obtain ⟨b,sb,ib⟩ := nr_radius_scale p anc ab su sv iu iv mx ym yz
  obtain ⟨_,_,_,_,_,_,dc,_,_,dt,_,nt⟩ := nr_reciprocal r hit inv mx ym
  exact ⟨x,y,m,d,b,iu,hit,inv,mx,ym,nm,sb,ib,(nr_thermal r hit inv mx ym).mpr
    ⟨i,b,ph,sb,ib,fun _ _ => nr_unique p ab dc dt nt ph sb ib⟩⟩

/-- Two and its reciprocal are available from the chart itself. -/
theorem nr_two (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f) :
    ∃ u v, Plus Q e f e e u ∧ SquareValue Q e f u ∧ Times Q e f u v e ∧ u≠v := by
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨u,ee⟩ := op.sum_exists p.origin re re
  have su := square_sum p anc (unit_square p) (unit_square p) ee
  have nu := norm_sum_live p (unit_square p) (unit_square p) p.unit ee
  obtain ⟨v,_,_,uv,_⟩ := p.two_sided_inverse ee.1 nu
  refine ⟨u,v,ee,su,uv,?_⟩
  rintro rfl
  have ue := ordered_heat_root_unique p ab su (unit_square p) uv (p.unit_left re)
  exact p.unit (op.cancel p.origin (ue ▸ ee) (op.plus_zero re p.origin) ▸ p.origin)

#print axioms nr_realize
#print axioms nr_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
