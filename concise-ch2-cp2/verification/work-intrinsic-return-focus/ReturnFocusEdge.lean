import ReturnResidualSolution
import ReturnResidualModels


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

/-- The antipode is the only polar product of a unit and a square
    that meets the unit. No scalar commutation is needed. -/
theorem fc_minus (p : Spine Q e f o) (anc : Anchor Q e) (sq : SquareValue Q e f b)
    (ud : UnitFactor Q e f d) (db : Times Q e f d b a) (hit : Q e a) :
    b=e ∧ Plus Q e f e d o := by
  obtain ⟨_,z,neg⟩ := (anchor_edge p.incidence p.moves anc (product_axis db)).mp hit
  obtain rfl := p.pin z
  obtain ⟨j,dj,unit⟩ := ud
  have inv := rs_reverse_unit p unit
  have uj : UnitFactor Q e f j := ⟨d,dj.reverse p,inv⟩
  have be := rs_norm_unit p sq (rs_product_unit p uj (antipode_unit p neg)
    (p.inverse_undo inv db))
  subst b
  obtain rfl := p.incidence.rays.single db (p.unit_right dj.radial)
  exact ⟨rfl,neg⟩

/-- At one arbitrary input the square of a common motion makes
    contact. This determines its phase before there is a field. -/
theorem fc_phase (p : Spine Q e f o) (anc : Anchor Q e)
    (d : sc_pair Q D D) (ei : D e i) (xy : D x y) (yz : D y z) (hit : Q z x) :
    Projective.pairing Q e x x e ∧ AxialPhase Q e f o i := by
  have ui := rs_unit p anc d ei
  obtain ⟨a,ii⟩ := p.product ui.radial ui.radial
  have sq := sc_join d d
  have ea : Chain D D e a := by
    obtain ⟨u,iu⟩ := d.1.1 i
    exact (p.incidence.rays.single (sc_product p d ei ui.radial iu) ii) ▸
      (show Chain D D e u from ⟨i,ei,iu⟩)
  have scale := Paired.move_scale p (sc_parallel p sq) (sc_fixed p sq) ea
    (show Chain D D x z from ⟨y,xy,yz⟩)
  obtain ⟨n,_,xx,_⟩ := pair_value p x x
  obtain ⟨v,an⟩ := p.product (product_axis ii) xx.1
  have edge := (pair_hit p (scale_pairing_left p scale xx an)).mp hit
  obtain ⟨ne,neg⟩ := fc_minus p anc (diagonal_square p anc xx) (rs_product_unit p ui ui ii) an edge
  obtain ⟨j,adj,unit⟩ := ui
  have ja := p.inverse_undo (rs_reverse_unit p unit) ii
  exact ⟨ne ▸ xx,j,adj,unit,(Seed.moves p.incidence p.moves).commute p.origin
    (p.left_dist neg (p.unit_right adj.1) ja (p.times_zero_right adj.1))⟩

#print axioms fc_minus
#print axioms fc_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
