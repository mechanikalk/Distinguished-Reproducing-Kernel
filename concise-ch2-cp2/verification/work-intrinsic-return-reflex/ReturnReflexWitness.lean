import ReturnExposureSigned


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

theorem rf_minus (p : Spine Q e f o) (anc : Anchor Q e)
    (ra : Radial Q e a) (rb : Radial Q e b) (ha : Q e a) (hb : Q e b) : a=b := by
  obtain ⟨_,oa,ea⟩ := (anchor_edge p.incidence p.moves anc ra).mp ha
  obtain ⟨_,ob,eb⟩ := (anchor_edge p.incidence p.moves anc rb).mp hb
  exact (Seed.moves p.incidence p.moves).cancel p.origin (p.pin oa ▸ ea) (p.pin ob ▸ eb)

/-- A live probe attaining any prescribed reading, even the zero reading. -/
theorem rf_live (p : Spine Q e f o) (nw : ¬ Origin Q w) (ra : Radial Q e a) :
    ∃ k, ¬ Origin Q k ∧ Projective.pairing Q e w k a := by
  obtain ⟨v,hv⟩ := row_probe_value p nw ra
  rcases ev_origin p v with ov|nv
  · obtain rfl := p.pin ov
    obtain rfl := pair_unique p hv (pair_origin p w)
    obtain ⟨_,j,m,wj,rj⟩ := p.orbits.transitive w
    obtain ⟨k,kf⟩ := m.right f
    have nk : ¬ Origin Q k := fun ok => p.upright ((m.origin kf).mp ok)
    have test := m.flip.same kf (p.bridge_pin m.flip) wj ((p.low j).mp rj)
    exact ⟨k,nk,silent_pair p (fun t rt h => p.origin _ ((test t rt).mpr h))⟩
  exact ⟨v,nv,hv⟩

/-- Choose a single contact at which the known coefficient b
    produces a hit. That same hit detects any competing coefficient. -/
theorem rf_detector (p : Spine Q e f o) (anc : Anchor Q e)
    (nw : ¬ Origin Q w) (rb : Radial Q e b) :
    ∃ x k, Q x k ∧ ∀ {a v u}, ProjectiveScale Q e a x v → IntrinsicSum Q w v u →
      (Q u k ↔ a=b) := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,n,_,rn,_,hn⟩ := id anc
  have en := p.symmetric hn
  obtain ⟨l,bn⟩ := p.product rb rn
  obtain ⟨d,ld⟩ := op.solve p.origin (product_axis bn) rn
  have dl := op.commute p.origin ld
  obtain ⟨k,nk,wk⟩ := rf_live p nw ((p.incidence.projective_plus p.moves _ _ _).mpr ld).2.1
  obtain ⟨x,kx⟩ := row_probe_value p nk rn
  have hit := p.symmetric ((pair_hit p kx).mpr en)
  obtain ⟨j,rj,xk,_⟩ := pair_value p x k
  obtain rfl := rf_minus p anc rj rn ((pair_hit p xk).mp hit) en
  refine ⟨x,k,hit,?_⟩
  intro a v u sc sum
  constructor
  · intro h
    obtain ⟨_,aj⟩ := p.product sc.1 rj
    obtain ⟨_,dp⟩ := op.sum_exists p.origin wk.1 (product_axis aj)
    have uk := add_first p sum wk (scale_pairing_left p sc xk aj) dp
    have eq := rf_minus p anc dp.1 rj ((pair_hit p uk).mp h) en
    have t := op.cancel p.origin (eq ▸ dp) dl
    exact p.cancel_right (fun z => z _ hn) (t ▸ aj) bn
  intro eq
  obtain rfl := eq
  exact (pair_hit p (add_first p sum wk (scale_pairing_left p sc xk bn) dl)).mpr en

#print axioms rf_minus
#print axioms rf_live
#print axioms rf_detector
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
