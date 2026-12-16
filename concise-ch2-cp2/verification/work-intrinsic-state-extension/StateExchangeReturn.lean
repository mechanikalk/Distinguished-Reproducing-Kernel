import StateExchangeEdge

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


local notation "L" => Links K


/-- Neither image of the constructed exchange requires normalization
    by a scalar root. On the two axes its readings are prescribed by
    a motion and the inverse motion, respectively. -/
theorem se_swap (h : se_setup K e i o D) :
    se_turn L D i e i ∧ se_turn L D i i e ∧
    ∀ a, Partner K e a → ¬ Links K i a := by
  obtain ⟨ho,_,_,_,c,ei,oo,low,high,_⟩ := h
  obtain ⟨j,ij⟩ := c.1 i
  have oi := (high i).mpr ⟨i,.inl rfl,fun _ => Iff.rfl⟩
  have je := link (flip (c.bridge.same ei oo ij oi)) ((low e).mpr
    ⟨e,.inl rfl,fun _ => Iff.rfl⟩)
  have z : se_turn L D i e i := ⟨⟨i,ei,ident⟩,j,ij,je⟩
  exact ⟨z,⟨z.2,z.1⟩,fun a pa ia => ho a ((total_on_line oi pa.aligned).mpr ia)⟩

/-- The shared-neighbor condition follows from the other tests,
    including one actual incident edge. Axis coverage suffices here. -/
theorem se_contact (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (ex : Links K e x) :
    cm_contact K e := by
  obtain ⟨i,D,pi,h⟩ := se_prepare g cov near many ex
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  obtain ⟨_,pt,et⟩ := lg_probe g cov near (g.varies (g.productive.mp pop) many) ex
  have joint (u v : X) (p : Same L e u v) (q : Same L i u v) : SameRow L u v :=
    g.joint p ((cm_partner_same pi u v).mp q)
  obtain ⟨ei,ie,quiet⟩ := se_swap h
  exact ⟨x,_,i,e,ex,se_coupled h joint et pt,ei,ie,ex,quiet⟩

theorem se_return (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) (ex : Links K e x) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o :=
  cm_return g ax near (se_contact g (pp_cover ax) near many ex)

theorem se_exact :
    ((∃ f, OrbitEquation K e f o) ∧ pp_axis K e o ∧ lg_near K e ∧
      (∃ a b : X, a≠b) ∧ (∃ x, Links K e x)) ↔ ∃ i, ReturnsAt K e i o := by
  constructor
  · rintro ⟨⟨_,g⟩,ax,near,many,_,ex⟩
    obtain ⟨_,_,r⟩ := se_return g ax near many ex
    exact ⟨_,r⟩
  rintro ⟨_,r⟩
  obtain ⟨x,ex,_⟩ := px_contact r
  exact ⟨⟨_,r.2⟩,pp_axis_of r,fun z _ => r.rawOrient z,
    px_many (px_cross_of_return r),x,ex⟩

theorem se_growth :
    ((∃ f, OrbitEquation K e f o) ∧ pp_axis K e o ∧ lg_near K e ∧
      (∃ a b : X, a≠b) ∧ (∃ x, Links K e x) ∧ pp_grows K e o) ↔
      ∃ i, pp_input K e i o := by
  constructor
  · rintro ⟨g,ax,near,many,edge,grow⟩
    obtain ⟨_,r⟩ := se_exact.mp ⟨g,ax,near,many,edge⟩
    exact ⟨_,pp_growth.mpr ⟨r,grow⟩⟩
  rintro ⟨i,d⟩
  obtain ⟨r,grow⟩ := pp_growth.mp d
  obtain ⟨g,ax,near,many,edge⟩ := se_exact.mpr ⟨i,r⟩
  exact ⟨g,ax,near,many,edge,grow⟩

#print axioms se_swap
#print axioms se_contact
#print axioms se_return
#print axioms se_exact
#print axioms se_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
