import ReturnResidualScalar
import ReturnResidualFaithful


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

/-- A unit factor and the inverse of its adjoint coincide. Thus the
    paired motions agree at e and faithfulness identifies all their rows. -/
theorem rs_common (p : Spine Q e f o) (anc : Anchor Q e) (loc : ct_axis Q e o)
    (ua : UnitFactor Q e f a) : ∃ M, sc_pair Q M M ∧ M e a := by
  obtain ⟨k,adj,ak⟩ := ua
  have ⟨na,nk⟩ := live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ak) p.unit
  obtain ⟨M,N,m,ea⟩ := (ct_partner loc adj.radial).resolve_left
    (fun eq => na (eq.symm ▸ p.origin))
  obtain ⟨b,be⟩ := m.2.1.2.1 e
  have bk := adjoint_unique p (rs_adjoint p anc m ea be) adj
  subst b
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  have swap := sc_swap sym m
  obtain ⟨j,ej⟩ := m.2.1.1 e
  have ja := p.cancel_right nk (sc_product p swap ej adj.1 be) ak
  subst j
  have neq : e≠o := fun eq => p.unit (eq.symm ▸ p.origin)
  refine ⟨M,⟨m.1,m.1,?_⟩,ea⟩
  intro x y u v xu yv
  obtain ⟨w,yw⟩ := m.2.1.1 y
  have row := ct_faithful sym p.unit neq loc m swap ea ej (fun _ => Iff.rfl) yv yw
  exact (m.2.2 xu yw).trans ⟨fun h => p.symmetric ((row u).mpr (p.symmetric h)),
    fun h => p.symmetric ((row u).mp (p.symmetric h))⟩

/-- Evaluate both orders of the common motions at e. Separation turns
    agreement of their rows into a single value for both products. -/
theorem rs_unit_commute (p : Spine Q e f o) (anc : Anchor Q e) (loc : ct_axis Q e o)
    (sep : ∀ x y, SameRow Q x y → x=y)
    (comm : ∀ M D, sc_pair Q M M → sc_pair Q D D →
      ∀ {x y z}, Chain M D x y → Chain D M x z → SameRow Q y z)
    {a b : X} (ua : UnitFactor Q e f a) (ub : UnitFactor Q e f b) :
    CommutesAt Q e f a b := by
  obtain ⟨M,m,ea⟩ := rs_common p anc loc ua
  obtain ⟨D,d,eb⟩ := rs_common p anc loc ub
  obtain ⟨y,ay⟩ := d.1.1 a
  obtain ⟨z,bz⟩ := m.1.1 b
  obtain rfl := sep y z (comm M D m d (x:=e) ⟨a,ea,ay⟩ ⟨b,eb,bz⟩)
  exact ⟨_,sc_product p m ea ub.radial bz,sc_product p d eb ua.radial ay⟩

#print axioms rs_common
#print axioms rs_unit_commute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
