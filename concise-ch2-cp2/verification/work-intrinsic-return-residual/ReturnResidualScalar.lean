import ReturnResidualAdjoint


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

/-- An outward leg followed by the reverse of its partner records
    z† z. The order matters before commutation is known. -/
theorem rs_norm (p : Spine Q e f o) (anc : Anchor Q e)
    (m : sc_pair Q M N) (ez : M e z) (bz : N b z) : SquareValue Q e f b := by
  obtain ⟨k,ke⟩ := m.2.1.2.1 e
  have zk := rs_adjoint p anc m ez ke
  have rev := rb_shift_back (sc_swap (fun _ _ => p.symmetric) m)
  exact ⟨k,z,zk.reverse p,sc_product p rev ke zk.radial bz⟩

theorem rs_unit (p : Spine Q e f o) (anc : Anchor Q e)
    (m : sc_pair Q D D) (ed : D e d) : UnitFactor Q e f d := by
  obtain ⟨k,ke⟩ := m.1.2.1 e
  have dk := rs_adjoint p anc m ed ke
  exact ⟨k,dk,sc_product p m ed dk.1 ke⟩

/-- Read a geometric meeting as an ordered polar product.
    The common factor acts twice on the left. -/
theorem rs_read (p : Spine Q e f o) (anc : Anchor Q e)
    (m : sc_pair Q M N) (g : sc_pair Q D D)
    (ez : M e z) (bz : N b z) (bt : D b t) (ta : D t a) :
    SquareValue Q e f b ∧ ∃ d c,
      UnitFactor Q e f d ∧ Times Q e f d d c ∧ Times Q e f c b a := by
  have sq := rs_norm p anc m ez bz
  obtain ⟨d,ed⟩ := g.1.1 e
  have un := rs_unit p anc g ed
  obtain ⟨c,dd⟩ := p.product un.radial un.radial
  have db := sc_product p g ed (norm_square_fixed p sq).radial bt
  exact ⟨sq,d,c,un,dd,p.associate dd db (sc_product p g ed (product_axis db) ta)⟩

#print axioms rs_norm
#print axioms rs_unit
#print axioms rs_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
