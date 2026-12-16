import ContactSelectionEntry
import OrderedGeometryPhase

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

/-- The norm of a positive factor taking a unit product to minus
    one is one. Positivity resolves the sign of the square root. -/
theorem contact_unit_factor (p : Spine Q e f o) (ab : Abelian Q e f)
    (adj : Adjoint Q e f a b) (unit : Times Q e f a b e)
    (aa : Times Q e f a a u) (sn : SquareValue Q e f x)
    (un : Times Q e f u x m) (minus : Plus Q e f e m o) : x=e := by
  obtain ⟨v,bb⟩ := p.product adj.1 adj.1
  have uv : Times Q e f u v e := product_rectangle p ab aa bb unit unit (p.unit_left (.inl rfl))
  have fx := norm_square_fixed p sn
  obtain ⟨fm,mm⟩ := antipode_data p minus
  obtain ⟨t,vt⟩ := p.product (product_axis bb) fx.1
  have mt : m=t := adjoint_unique p fm ((adj.product p adj aa bb).product p fx un (ab vt))
  have vm : Times Q e f v x m := mt.symm ▸ vt
  obtain ⟨q,nn⟩ := p.product fx.1 fx.1
  have eq : Times Q e f e q e := product_rectangle p ab uv nn un vm mm
  have qe : q=e := p.incidence.rays.single (p.unit_left (product_axis nn)) eq
  exact ordered_heat_root_unique p ab sn (unit_square p) (qe ▸ nn : Times Q e f x x e)
    (p.unit_left (.inl rfl))

/-- A central comparison symmetry is tested at an arbitrary point.
    Neither the point's norm nor the order of the motion is prescribed. -/
theorem contact_central_radius (r : ReturnsAt K e f o) (g : CentralMotion K D)
    (ea : D e a) (xy : D x y) (yz : D y z) (hit : Links K z x) :
    Projective.pairing (Links K) e x x e ∧ ∃ b, Cycle.OrthogonalOutputs K a b := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨⟨b,adj,unit⟩,sc⟩ := ordered_central_read r g ea
  obtain ⟨u,aa⟩ := p.product adj.radial adj.radial
  have opp : ProjectiveScale (Links K) e u x z := (ordered_scale_square p aa).mpr ⟨y,sc _ _ xy,sc _ _ yz⟩
  obtain ⟨n,_,xx,_⟩ := pair_value p x x
  have sn := diagonal_square p anc xx
  obtain ⟨m,un⟩ := p.product (product_axis aa) xx.1
  have edge := (pair_hit p (scale_pairing_left p opp xx un)).mp hit
  obtain ⟨t,zero,minus⟩ := (anchor_edge p.incidence p.moves anc (product_axis un)).mp edge
  have neg : Plus (Links K) e f e m o := (p.pin zero) ▸ minus
  have ne : n=e := contact_unit_factor p ab adj unit aa sn un neg
  have um : u=m := p.incidence.rays.single (p.unit_right (product_axis aa))
    (ne ▸ un : Times (Links K) e f u e m)
  have bm := ab (p.associate (um ▸ aa : Times (Links K) e f a a m) unit (p.unit_right adj.radial))
  have sg := (Seed.moves p.incidence p.moves).commute p.origin
    (p.left_dist neg (p.unit_right adj.1) bm (p.times_zero_right adj.1))
  exact ⟨ne ▸ xx,b,(Cycle.output_iff r).mpr ⟨adj,unit,sg⟩⟩

/-- No marks appear in the contact test. The central symmetry is
    allowed to be a relation, and comparison is on rows. -/
theorem contact_central (r : ReturnsAt K e f o) :
    (∃ D x y z, CentralMotion K D ∧ D x y ∧ D y z ∧ Links K z x) ↔
      ordered_cycle K := by
  constructor
  · rintro ⟨D,x,y,z,g,xy,yz,hit⟩
    obtain ⟨a,ea⟩ := g.1.1 e
    exact (ordered_cycle_iff r).mpr ((Cycle.roots r).mp
      ⟨a,(contact_central_radius r g ea xy yz hit).2⟩)
  intro cyc
  obtain ⟨T,a,m,g,ea,am,me⟩ := (contact_phase r (fun _ _ => Iff.rfl)).mpr cyc
  obtain ⟨b,h⟩ := contact_phase_read r g ea am me
  obtain ⟨adj,mul,_⟩ := (Cycle.output_iff r).mp h
  exact ⟨ProjectiveScale (Links K) e a,e,a,m,ordered_central_scale r ⟨b,adj,mul⟩,ordered_central_mark r.spine adj.radial,
    ⟨adj.radial,T,m,g,ea,am,fun _ => Iff.rfl⟩,me⟩

/-- The same central motion that witnesses the contact acts by a single
    phase on all points. Four of its steps return the original row. -/
theorem contact_central_action (r : ReturnsAt K e f o) (g : CentralMotion K D)
    (xy : D x y) (yz : D y z) (hit : Links K z x) :
    ∃ A, ordered_phase r.spine A ∧ ordered_products r.spine (ordered_scale r.spine A) ∧
      (∀ u v, D u v → ordered_geometry_action r.spine A u v) ∧
      (∀ u v w s t, D u v → D v w → D w s → D s t → SameRow (Links K) u t) := by
  obtain ⟨a,ea⟩ := g.1.1 e
  obtain ⟨_,b,out⟩ := contact_central_radius r g ea xy yz hit
  obtain ⟨adj,_,sign⟩ := (Cycle.output_iff r).mp out
  let A := polar_code_of a adj.radial
  have ax : A.val a := rfl
  have ph := (ordered_phase_read r ax ((polar_code_neg_read r.spine ax).mpr sign)).mpr out
  have P := ordered_pair (Links K) e
  have acts : ∀ u v, D u v → ordered_geometry_action r.spine A u v :=
    fun u v d => (ordered_geometry_scale r.spine ax u v).mpr ((ordered_central_read r g ea).2 u v d)
  refine ⟨A,ph,ordered_words r ph (fun _ => P.refl _),acts,?_⟩
  intro u v w s t uv vw ws st
  exact ((ordered_geometry_phase_turn r ph).2.2.2.1 u t).mp
    ⟨v,w,s,acts _ _ uv,acts _ _ vw,acts _ _ ws,acts _ _ st⟩

#print axioms contact_central_action
#print axioms contact_unit_factor
#print axioms contact_central_radius
#print axioms contact_central
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
