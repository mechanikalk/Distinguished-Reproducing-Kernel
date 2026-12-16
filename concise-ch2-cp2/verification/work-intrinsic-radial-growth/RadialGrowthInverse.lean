import RadialGrowthImage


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

/-- The compact radius is recovered from every interior point. -/
theorem rg_gap (r : ReturnsAt K e f o) (iy : UnitInterior (Links K) y)
    (yy : Projective.pairing (Links K) e y y b) :
    ∃ n t, SquareValue (Links K) e f n ∧
      ∀ x, Projective.pairing (Links K) e x x n →
        Projective.metric (Links K) e true o x b t := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨t,⟨q,yq,qt⟩,st,nt⟩ := (unit_interior_iff p anc y).mp iy
  obtain rfl := pair_unique p yq yy
  have tq := op.commute p.origin ((add _ _ _).mp qt)
  obtain ⟨u,ru,_,tu,ut,_⟩ := p.two_sided_inverse (norm_square_fixed p st).1 nt
  obtain ⟨n,qu⟩ := p.product yq.1 ru
  have sn := square_product p (unit_central ab) (diagonal_square p anc yq)
    (square_inverse p (unit_central ab) st tu) qu
  have sum := p.right_dist tq tu qu (p.unit_left ru)
  refine ⟨n,t,sn,?_⟩
  intro x xx
  have pos : Projective.form (Links K) e true x x u := ⟨n,xx,(add _ _ _).mpr sum⟩
  obtain ⟨w,met⟩ := (base_spread p anc pos).mpr ut
  have eq := op.cancel p.origin (norm_compact p anc ab met).2.2 tq
  exact eq ▸ met

theorem rg_inverse (r : ReturnsAt K e f o) (iy : UnitInterior (Links K) y) :
    ∃ x b t, Projective.metric (Links K) e true o x b t ∧
      Projective.pairing (Links K) e y y b ∧ Projective.pairing (Links K) e x y o := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨b,_,yy,_⟩ := pair_value p y y
  obtain ⟨n,t,sn,get⟩ := rg_gap r iy yy
  obtain ⟨x,xx,yx⟩ := perpendicular_square p anc y sn
  exact ⟨x,b,t,get x xx,yy,square_zero_flip p yx⟩

theorem rg_same (r : ReturnsAt K e f o)
    (met : Projective.metric (Links K) e true o x b t)
    (yy : Projective.pairing (Links K) e y y b) :
    K x x a ↔ Dual (Links K) e false y y a := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  constructor
  · exact fun k => (rg_image r k met yy).2.2.2
  intro h
  obtain ⟨d,_,k,_⟩ := Release.rises r x
  obtain ⟨_,_,_,one⟩ := Polar.dual_value p anc ab false y y
  have eq := (one d ((rg_image r k met yy).2.2.2)).trans (one _ h).symm
  exact eq ▸ k

#print axioms rg_gap
#print axioms rg_inverse
#print axioms rg_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
