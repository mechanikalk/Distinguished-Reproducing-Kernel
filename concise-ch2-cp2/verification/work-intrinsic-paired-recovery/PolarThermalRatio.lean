import PolarThermalMake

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

/-- Divide a Pythagorean identity by the square of one of its
    legs. All terms and their signs are represented on the axis. -/
theorem polar_thermal_ratio (p : Spine Q e f o) (comm : Abelian Q e f)
    (su : SquareValue Q e f u) (nu : ¬ Origin Q u)
    (sw : SquareValue Q e f w)
    (uu : Times Q e f u u a) (vv : Times Q e f v v b) (ww : Times Q e f w w c)
    (sum : Plus Q e f a b c) (ku : Times Q e f k u v) (kk : Times Q e f k k d) :
    ∃ t h, SquareValue Q e f t ∧ Times Q e f t t h ∧ Plus Q e f e d h := by
  obtain ⟨t,rt,tu,_⟩ := p.divide_right (product_axes uu).1 nu (product_axes ww).1
  have st := square_remove p (unit_central comm) su nu (comm tu) sw
  obtain ⟨h,tt⟩ := p.product rt rt
  have hc := product_rectangle p comm tt uu tu tu ww
  have db := product_rectangle p comm kk uu ku ku vv
  obtain ⟨l,el⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (a:=e) (.inl rfl) (product_axis kk)
  obtain ⟨_,la⟩ := p.product el.1 (product_axis uu)
  have check := p.right_dist el (p.unit_left (product_axis uu)) db la
  have eq := (Seed.moves p.incidence p.moves).single p.origin sum check
  have ident := p.cancel_right (p.product_nonzero nu nu uu) (eq ▸ hc) la
  exact ⟨t,h,st,tt,ident.symm ▸ el⟩

/-- Turn and rescale a unit direction using the two legs.
    Its conjugate is the opposite direction, and its temperature
    is represented at the midpoint. -/
theorem polar_thermal_leg (law : ReturnsAt K e f o)
    (su : SquareValue (Links K) e f u) (nu : ¬ Origin (Links K) u)
    (sv : SquareValue (Links K) e f v) (sw : SquareValue (Links K) e f w)
    (uu : Times (Links K) e f u u a) (vv : Times (Links K) e f v v b)
    (ww : Times (Links K) e f w w c) (sum : Plus (Links K) e f a b c)
    (ku : Times (Links K) e f k u v)
    (ij : Adjoint (Links K) e f i j) (unit : Times (Links K) e f i j e)
    (sign : Plus (Links K) e f i j o) (ki : Times (Links K) e f k i x) :
    (∃ z, Adjoint (Links K) e f x z ∧ Plus (Links K) e f x z o) ∧
      ∃ t, Temperature.Response K e f x 3 2 t := by
  obtain ⟨p,_,comm,_⟩ := geometry law
  have sk := square_remove p (unit_central comm) su nu (comm ku) sv
  have fk := norm_square_fixed p sk
  obtain ⟨_,kj⟩ := p.product fk.1 ij.1
  have xz := fk.product p ij ki (comm kj)
  have neg := p.left_dist sign ki kj (p.times_zero_right fk.1)
  obtain ⟨d,kk⟩ := p.product fk.1 fk.1
  have xx := line_pair p xz.radial xz
    (product_rectangle p comm ki kj kk unit (p.unit_right (product_axis kk)))
  obtain ⟨_,_,st,tt,add⟩ := polar_thermal_ratio p comm su nu sw uu vv ww sum ku kk
  exact ⟨⟨_,xz,neg⟩,polar_thermal_make law xx add st tt⟩

#print axioms polar_thermal_ratio
#print axioms polar_thermal_leg
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarThermal
