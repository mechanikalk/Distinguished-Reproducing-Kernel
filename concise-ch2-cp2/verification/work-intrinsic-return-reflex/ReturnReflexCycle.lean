import ReturnReflexForce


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

/-- Two displacements return the old row on some common contact.
    Neither a primitive negation nor a signed unit enters here. -/
def rf_cycle (Q : X → X → Prop) (A : X → X → X → X → Prop) (x t : X) :=
  ∃ k w u v, Q w k ∧ Q u k ∧ A x k w u ∧ A t k u v ∧ SameRow Q v w

theorem rf_shift (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (hw : Q w k) (act : A x k w u) : IntrinsicSum Q u x w := by
  obtain ⟨_,v,wk,sv,add⟩ := (deflect_iff p).mp (rf_force p anc r act)
  obtain ⟨_,zo,neg⟩ := (anchor_edge p.incidence p.moves anc wk.1).mp ((pair_hit p wk).mp hw)
  obtain ⟨a,xa⟩ := sum_full p x v
  have oa := pj_zero p zo (add_scaled p sv xa ((p.incidence.projective_plus p.moves _ _ _).mpr neg))
  subst a
  obtain ⟨b,ub⟩ := sum_full p u x
  have laws := sum_laws p
  have eq := laws.assoc add (negate_reverse p xa) ub (laws.reversible.zero p.origin w).2
  exact (laws.read laws.reversible.toProbeSum).mpr ⟨b,ub,eq⟩

theorem rf_cycle_test (p : Spine Q e f o) (ux : IntrinsicSum Q u x w)
    (vt : IntrinsicSum Q v t u) : SameRow Q v w ↔ IntrinsicSum Q x t o := by
  have laws := sum_laws p
  constructor
  · intro same
    obtain ⟨a,ta⟩ := sum_full p t x
    obtain ⟨b,vb⟩ := sum_full p v a
    have eq := laws.assoc vt ta ux vb
    have zero := laws.cancel (laws.reversible.zero p.origin v).2 vb
      (fun k => (same k).trans (eq k))
    have oa := p.pin (show Origin Q a from fun k h => p.origin k ((zero k).mpr h))
    subst a
    exact negate_reverse p ta
  intro h
  have eq := laws.assoc vt (negate_reverse p h) ux (laws.reversible.zero p.origin v).2
  exact fun k => (eq k).symm

theorem rf_cycle_iff (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A) :
    rf_cycle Q A x t ↔ IntrinsicSum Q x t o := by
  constructor
  · rintro ⟨_,_,_,_,wk,uk,aw,au,back⟩
    exact (rf_cycle_test p (rf_shift p anc r wk aw) (rf_shift p anc r uk au)).mp back
  intro sum
  have perp : ∃ k, ¬ Origin Q k ∧ Projective.pairing Q e x k o := by
    rcases ev_origin p x with ox|nx
    · exact ⟨e,p.unit,p.pin ox ▸ origin_pair p e⟩
    exact rf_live p nx (zero_axis p.origin)
  obtain ⟨k,nk,xk⟩ := perp
  obtain ⟨_,_,_,rn,_,hn⟩ := id anc
  obtain ⟨w,kw⟩ := row_probe_value p nk rn
  have wk := p.symmetric ((pair_hit p kw).mpr (p.symmetric hn))
  obtain ⟨u,aw⟩ := rf_take r x k w
  have ux := rf_shift p anc r wk aw
  obtain ⟨_,ra,uk,_⟩ := pair_value p u k
  have same := add_first p ux uk xk ((Seed.moves p.incidence p.moves).plus_zero ra p.origin)
  have hit := (pair_hit p uk).mpr ((pair_hit p same).mp wk)
  obtain ⟨v,au⟩ := rf_take r t k u
  exact ⟨k,w,u,v,wk,hit,aw,au,(rf_cycle_test p ux (rf_shift p anc r hit au)).mpr sum⟩

#print axioms rf_cycle
#print axioms rf_shift
#print axioms rf_cycle_test
#print axioms rf_cycle_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
