import PolarThermal

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarThermal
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
open Release RayCycle RowsTurn Temperature
open NativeIncidencePlane (Power)

theorem polar_thermal_shift (law : ReturnsAt K e f o)
    (ax : Adjoint (Links K) e f x i) (sq : Times (Links K) e f x i u)
    (add : Plus (Links K) e f e u a) (resp : Temperature.Response K e f x 3 2 w) :
    ∃ b, Adjoint (Links K) e f b b ∧ Times (Links K) e f b b a := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  have st : SquareValue (Links K) e f u := ⟨_,_,ax,sq⟩
  have fa := norm_square_fixed p (square_sum p anc (unit_square p) st add)
  have na := norm_sum_live p (unit_square p) st p.unit add
  obtain ⟨d,_,k,_⟩ := rises law x
  obtain ⟨_,ft,tt⟩ := polar_thermal_diagonal law k resp
  have ca := Range.returned_form law k
    (show Projective.form (Links K) e true x x a from
      ⟨u,line_pair p ax.radial ax sq,(p.incidence.projective_plus p.moves _ _ _).mpr add⟩)
  exact root_of_cube p ab fa na ca ft tt

/-- One compact zero and the reciprocal requirement force the
    skew sign of both entries. No sign is specified as input. -/
theorem polar_thermal_skew (law : ReturnsAt K e f o)
    (hit : K x y o) (inv : Times (Links K) e f x y e)
    (jy : Adjoint (Links K) e f y j) : Plus (Links K) e f y j o := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  have rx := (product_axes inv).1
  have nx := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr inv) p.unit).1
  obtain ⟨_,xj⟩ := p.product rx jy.1
  have cell := (pair_hit p (line_pair p rx jy xj)).mp ((compact_link law).mp hit)
  obtain ⟨_,oz,eq⟩ := (anchor_edge p.incidence p.moves anc (product_axis xj)).mp cell
  obtain rfl := p.pin oz
  obtain ⟨a,sum⟩ := op.sum_exists p.origin jy.radial jy.1
  obtain ⟨t,xt⟩ := p.product rx sum.1
  obtain rfl := op.single p.origin (p.left_dist sum inv xj xt) eq
  exact (p.cancel_right nx (ab xt) (p.times_zero_left rx)) ▸ sum

/-- The whole axis may be replaced by two specific temperatures.
    Their comparison is an old zero and their product the old unit. -/
theorem polar_thermal_pair (law : ReturnsAt K e f o)
    (hit : K x y o) (inv : Times (Links K) e f x y e)
    (tx : Temperature.Response K e f x 3 2 a) (ty : Temperature.Response K e f y 3 2 b) :
    CentreRoots K := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,xi⟩ := adjoint_exists p (product_axes inv).1
  obtain ⟨_,yj⟩ := adjoint_exists p (product_axes inv).2
  have sign := polar_thermal_skew law hit inv yj
  have ny := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr inv) p.unit).2
  obtain ⟨_,ji⟩ := p.product yj.1 xi.1
  obtain rfl := adjoint_unique p (adjoint_unit p) (xi.product p yj inv ji)
  obtain ⟨u,xx⟩ := p.product xi.radial xi.1
  obtain ⟨v,yy⟩ := p.product yj.radial yj.1
  have vu := product_rectangle p ab yy xx (ab inv) ji (p.unit_left (.inl rfl))
  obtain ⟨k,ek⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) (product_axis xx)
  obtain ⟨_,vk⟩ := p.product (product_axis yy) ek.1
  have ed := op.commute p.origin (p.left_dist ek (p.unit_right (product_axis yy)) vu vk)
  obtain ⟨_,fa,aa⟩ := polar_thermal_shift law xi xx ek tx
  obtain ⟨_,fb,bb⟩ := polar_thermal_shift law yj yy ed ty
  have nk := norm_sum_live p (unit_square p) ⟨_,_,xi,xx⟩ p.unit ek
  have root := root_ratio p ab vk nk fb bb fa aa
  obtain ⟨t,ph⟩ := (normalizable p ab yj sign ny yy).mpr root
  exact (centre_roots_iff law.source).mpr (phase_tests_iff.mpr
    ⟨law.source.diagonal.tests,t,phase_generator p anc ph⟩)

#print axioms polar_thermal_shift
#print axioms polar_thermal_skew
#print axioms polar_thermal_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarThermal
