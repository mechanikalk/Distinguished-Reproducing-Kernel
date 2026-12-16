import PolarThermalIff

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

/-- The represented mean of the two existing weights is precisely the
    response at the midpoint in inverse temperature. -/
theorem polar_thermal_mean (law : ReturnsAt K e f o)
    (one : Weight K e f x 1 a) (two : Weight K e f x 2 b) :
    Temperature.Response K e f x 3 2 w ↔
      SquareValue (Links K) e f w ∧
      ∃ v, Times (Links K) e f a b v ∧ Times (Links K) e f w w v := by
  obtain ⟨p,_,ab,_⟩ := geometry law
  obtain ⟨d,c,cell,sq,cb⟩ := two
  have da := (at_ceiling law cell).mp one
  obtain ⟨j,cd⟩ := p.product (product_axes cb).1 (product_axes da).1
  obtain ⟨v,m⟩ := p.product (product_axes da).2 (product_axes cb).2
  have wt : Weight K e f x 3 v := ⟨d,j,cell,⟨c,sq,cd⟩,
    product_rectangle p ab cd (ab m) cb da (p.unit_left (.inl rfl))⟩
  constructor
  · rintro ⟨sw,g,h,t,gg,cube,⟨_,⟨_,⟨_,rfl⟩,ew⟩,ww⟩,inv⟩
    obtain rfl := p.incidence.rays.single ew (p.unit_left (norm_square_fixed p sw).1)
    obtain ⟨_,_,_,_,only⟩ := weight law x 3
    have eq := (only _ wt).trans (only t ⟨_,_,gg,cube,inv⟩).symm
    exact ⟨sw,v,m,eq.symm ▸ ww⟩
  rintro ⟨sw,t,at',ww⟩
  obtain rfl := p.incidence.rays.single at' m
  have rw := (norm_square_fixed p sw).1
  obtain ⟨g,h,gg,cube,inv⟩ := wt
  exact ⟨sw,g,h,_,gg,cube,⟨_,⟨e,⟨rw,rfl⟩,p.unit_left rw⟩,ww⟩,inv⟩

/-- This criterion mentions no scalar field, phase element or choice
    of representatives for the incidence rows. -/
theorem polar_thermal_direction (law : ReturnsAt K e f o) :
    let Q := Links K
    let A := Cycle.Plane Q e f o
    let mean := fun x => ∃ a b v w, Weight K e f x 1 a ∧ Weight K e f x 2 b ∧
      SquareValue Q e f w ∧ Times Q e f a b v ∧ Times Q e f w w v
    (∃ x y, K x y o ∧ Times Q e f x y e ∧ mean x ∧ mean y) ↔
      ∃ x, ¬ Origin Q x ∧ ∀ D : X → X → Prop, Transport K D →
        (∀ a b c d, D a c → D b d → A a b → A c d) →
        ∀ z, D x z → Aligned Q x z := by
  intro Q A mean
  have read (x) : mean x ↔ ∃ w, Temperature.Response K e f x 3 2 w := by
    constructor
    · rintro ⟨a,b,v,w,one,two,sw,m,ww⟩
      exact ⟨w,(polar_thermal_mean law one two).mpr ⟨sw,v,m,ww⟩⟩
    rintro ⟨w,r⟩
    obtain ⟨a,one,_⟩ := weight law x 1
    obtain ⟨b,two,_⟩ := weight law x 2
    obtain ⟨sw,v,m,ww⟩ := (polar_thermal_mean law one two).mp r
    exact ⟨a,b,v,w,one,two,sw,m,ww⟩
  refine Iff.trans ?_ ((polar_thermal_iff law).symm.trans
    (PolarSpectral.polar_spectral_fixed_iff law))
  constructor
  · rintro ⟨x,y,hit,inv,mx,my⟩
    obtain ⟨a,tx⟩ := (read x).mp mx
    obtain ⟨b,ty⟩ := (read y).mp my
    exact ⟨x,y,a,b,hit,inv,tx,ty⟩
  rintro ⟨x,y,a,b,hit,inv,tx,ty⟩
  exact ⟨x,y,hit,inv,(read x).mpr ⟨a,tx⟩,(read y).mpr ⟨b,ty⟩⟩

#print axioms polar_thermal_mean
#print axioms polar_thermal_direction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarThermal
