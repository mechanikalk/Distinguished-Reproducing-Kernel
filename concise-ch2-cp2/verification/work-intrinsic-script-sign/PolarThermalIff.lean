import PolarThermalTriangle
import PolarSpectralTwo
import PolarCodeChart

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

/-- Two reciprocal, compact-orthogonal marks admitting the intermediate
    response detect exactly the central quarter-turn. -/
theorem polar_thermal_iff (law : ReturnsAt K e f o) :
    CentreRoots K ↔ ∃ x y a b, K x y o ∧ Times (Links K) e f x y e ∧
      Temperature.Response K e f x 3 2 a ∧ Temperature.Response K e f y 3 2 b := by
  constructor
  · intro roots
    obtain ⟨p,anc,ab,_⟩ := geometry law
    obtain ⟨i,j,outputs⟩ := (Cycle.roots law).mpr roots
    obtain ⟨ij,unit,sign⟩ := (Cycle.output_iff law).mp outputs
    obtain ⟨u,v,w,_,_,_,_,_,_,su,nu,sv,nv,sw,uu,vv,ww,sum⟩ := polar_thermal_triangle p anc
    obtain ⟨k,rk,ku,_⟩ := p.divide_right (product_axes uu).1 nu (product_axes vv).1
    obtain ⟨l,rl,lv,_⟩ := p.divide_right (product_axes vv).1 nv (product_axes uu).1
    obtain ⟨x,ki⟩ := p.product rk ij.radial
    obtain ⟨y,lj⟩ := p.product rl ij.1
    have kl := polar_thermal_legs_inv p ab nu nv ku lv
    have inv := product_rectangle p ab ki lj kl unit (p.unit_left (.inl rfl))
    obtain ⟨_,a,tx⟩ := polar_thermal_leg law su nu sv sw uu vv ww sum ku ij unit sign ki
    have op := Seed.moves p.incidence p.moves
    obtain ⟨⟨_,jy,opp⟩,b,ty⟩ := polar_thermal_leg law sv nv su sw vv uu ww
      (op.commute p.origin sum) lv (ij.reverse p) (ab unit) (op.commute p.origin sign) lj
    exact ⟨x,y,a,b,polar_thermal_flip law inv jy opp,inv,tx,ty⟩
  rintro ⟨_,_,_,_,hit,inv,tx,ty⟩
  exact polar_thermal_pair law hit inv tx ty

#print axioms polar_thermal_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarThermal
