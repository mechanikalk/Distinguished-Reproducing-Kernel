import PositiveStep

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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
open NativeIncidencePlane (Power)

/-- A represented root b of the shifted diagonal satisfies b ≥ 1.
    A point of squared radius b-1 therefore realizes b³ as a diagonal. -/
theorem positive_heat_image (r : ReturnsAt K e f o) (xx : K x x d)
    (resp : Temperature.Response K e f x 3 2 w) :
    ∃ y t, K y y t ∧ Times (Links K) e f t t d := by
  obtain ⟨p,anc,comm,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨u,ru,hx,_⟩ := pair_value p x x
  obtain ⟨a,ea⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) ru
  obtain ⟨b,sb,bb⟩ := (ordered_heat_point r hx ea).mp ⟨w,resp⟩
  have rb := (product_axes bb).1
  have su := diagonal_square p anc hx
  have na := norm_sum_live p (unit_square p) su p.unit ea
  have mul := p.incidence.projective_times p.moves
  have nb := (live_factors p ((mul _ _ _).mpr bb) na).1
  have re : Radial (Links K) e e := .inl rfl
  have b2 : Power (Links K) e f b 2 a := ⟨b,⟨e,⟨rb,rfl⟩,p.unit_left rb⟩,bb⟩
  have e2 : Power (Links K) e f e 2 e := ⟨e,⟨e,⟨re,rfl⟩,p.unit_left re⟩,p.unit_left re⟩
  obtain ⟨v,sv,ev⟩ := Range.power_order_reflect p anc comm (unit_square p) sb nb
    (Nat.le.step (Nat.le.refl)) e2 b2 ⟨u,su,ea⟩
  obtain ⟨y,hy,_⟩ := perpendicular_square p anc e sv
  obtain ⟨t,_,yy,_⟩ := rises r y
  have add := p.incidence.projective_plus p.moves
  have ca := Range.returned_form r xx
    (show Projective.form (Links K) e true x x a from ⟨u,hx,(add _ _ _).mpr ea⟩)
  have cb := Range.returned_form r yy
    (show Projective.form (Links K) e true y y b from ⟨v,hy,(add _ _ _).mpr ev⟩)
  exact ⟨y,t,yy,cube_product p comm bb cb cb ca⟩

/-- The index (3,2) has disappeared from the condition on the left. -/
theorem positive_heat_iff (r : ReturnsAt K e f o) (xx : K x x d) :
    (∃ y t u, K y y t ∧ K t t u ∧ K d e u) ↔ ∃ w, Temperature.Response K e f x 3 2 w := by
  constructor
  · rintro ⟨_,_,_,yy,tt,de⟩
    exact (ordered_heat_cell r xx).mpr ⟨_,(Temperature.diagonal r yy).1,
      (positive_step r xx yy).mp ⟨_,tt,de⟩⟩
  rintro ⟨_,resp⟩
  obtain ⟨y,t,yy,tt⟩ := positive_heat_image r xx resp
  obtain ⟨u,cell,de⟩ := (positive_step r xx yy).mpr tt
  exact ⟨y,t,u,yy,cell,de⟩

theorem positive_ladder_iff (r : ReturnsAt K e f o) :
    positive_ladder K e ↔ ∀ x, ∃ w, Temperature.Response K e f x 3 2 w := by
  constructor
  · intro law x
    obtain ⟨_,_,k,_⟩ := rises r x
    exact (positive_heat_iff r k).mp (law _ _ k)
  exact fun h x _ k => (positive_heat_iff r k).mpr (h x)

#print axioms positive_heat_image
#print axioms positive_heat_iff
#print axioms positive_ladder_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
