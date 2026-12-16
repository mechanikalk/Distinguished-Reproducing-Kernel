import PolarThermalRatio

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

open NativeIncidencePlane (Numeral)

/-- The 3-4-5 identity is computed internally with the recovered
    numeral sum and product, including positivity of the lengths. -/
theorem polar_thermal_triangle (p : Spine Q e f o) (anc : Anchor Q e) :
    ∃ u v w a b c, Numeral Q e f 3 u ∧ Numeral Q e f 4 v ∧ Numeral Q e f 5 w ∧
      SquareValue Q e f u ∧ ¬ Origin Q u ∧ SquareValue Q e f v ∧ ¬ Origin Q v ∧
      SquareValue Q e f w ∧ Times Q e f u u a ∧ Times Q e f v v b ∧
      Times Q e f w w c ∧ Plus Q e f a b c := by
  obtain ⟨u,hu,mu,_⟩ := Temperature.index_value p 3
  obtain ⟨v,hv,mv,_⟩ := Temperature.index_value p 4
  obtain ⟨w,hw,mw,_⟩ := Temperature.index_value p 5
  obtain ⟨_,uu⟩ := p.product mu.radial mu.radial
  obtain ⟨_,vv⟩ := p.product mv.radial mv.radial
  obtain ⟨_,ww⟩ := p.product mw.radial mw.radial
  obtain ⟨_,add⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis uu) (product_axis vv)
  have nine := History.index_product p hu hu uu
  have sixteen := History.index_product p hv hv vv
  obtain ⟨_,_,_,only⟩ := Temperature.index_value p 25
  have eq := (only _ (History.index_sum p nine sixteen add)).trans
    (only _ (History.index_product p hw hw ww)).symm
  have pos : 1 ≤ 3 := Nat.le.step (Nat.le.step (Nat.le.refl))
  obtain ⟨su,nu⟩ := Temperature.index_positive p anc hu pos
  obtain ⟨sv,nv⟩ := Temperature.index_positive p anc hv (Nat.le.step pos)
  exact ⟨u,v,w,_,_,_,hu,hv,hw,su,nu,sv,nv,
    (Temperature.index_positive p anc hw (Nat.le.step (Nat.le.step pos))).1,uu,vv,ww,eq ▸ add⟩

theorem polar_thermal_flip (law : ReturnsAt K e f o)
    (inv : Times (Links K) e f x y e)
    (jy : Adjoint (Links K) e f y j) (opp : Plus (Links K) e f y j o) : K x y o := by
  obtain ⟨p,anc,_,_⟩ := geometry law
  have rx := (product_axes inv).1
  obtain ⟨_,xj⟩ := p.product rx jy.1
  have z := p.left_dist opp inv xj (p.times_zero_right rx)
  exact (compact_link law).mpr ((pair_hit p (line_pair p rx jy xj)).mpr
    ((anchor_edge p.incidence p.moves anc (product_axis xj)).mpr ⟨_,p.origin,z⟩))

theorem polar_thermal_legs_inv (p : Spine Q e f o) (ab : Abelian Q e f)
    (nu : ¬ Origin Q u) (nv : ¬ Origin Q v)
    (ku : Times Q e f k u v) (lv : Times Q e f l v u) :
    Times Q e f k l e := by
  obtain ⟨_,kl⟩ := p.product (product_axes ku).1 (product_axes lv).1
  obtain ⟨_,uv⟩ := p.product (product_axes ku).2 (product_axes lv).2
  have id := product_rectangle p ab kl uv ku lv (ab uv)
  have eq := p.cancel_right (p.product_nonzero nu nv uv) id (p.unit_left (product_axis uv))
  exact eq ▸ kl

#print axioms polar_thermal_triangle
#print axioms polar_thermal_flip
#print axioms polar_thermal_legs_inv
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarThermal
