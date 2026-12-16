import RelationalCriterion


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

/-- The missing diagonal is equivalent to actual motion of the binary
    probes. On return one can exchange two names in both the relation
    and the table. The exchange may require a new transverse mark. -/
theorem rl_motion_iff (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rule : rl_rule L e f o) :
    (¬ K e e e ↔ ∃ D x y, ProbeSymmetry L D ∧ D x y ∧ x≠y) ∧
    (¬ K e e e ↔ ∃ i, Partner K f i ∧ pp_input K e i o ∧ e≠i ∧
      ∃ D, ProbeSymmetry L D ∧ Transport K D ∧ D e i ∧ D i e) := by
  have forward (miss : ¬ K e e e) := (rl_selected g part miss rule).2.2
  have back (move : ∃ D x y, ProbeSymmetry L D ∧ D x y ∧ x≠y) : ¬ K e e e := by
    obtain ⟨D,x,y,m,xy,ne⟩ := move
    obtain ⟨ho,live,ax⟩ := rl_marks g part rule.1 (rl_motion g part m.coupled) xy ne
    obtain ⟨_,_,_,_,h⟩ := rl_recover g part rule.1 (rl_global g part ho live ax rule.2)
      (rl_pivot g part ho ax rule.2) ho live
    exact ob_missed (pp_exact.mp h).1
  refine ⟨⟨?_,back⟩,⟨?_,?_⟩⟩
  · intro miss
    obtain ⟨i,_,h⟩ := forward miss
    have r := (pp_exact.mp h).1
    obtain ⟨D,p,ei,_⟩ := probe_exchange r.spine
    exact ⟨D,e,i,p,ei,(ob_exchange r).1⟩
  · intro miss
    obtain ⟨i,pi,h⟩ := forward miss
    have r := (pp_exact.mp h).1
    obtain ⟨D,p,ei,ie⟩ := probe_exchange r.spine
    exact ⟨i,pi,h,(ob_exchange r).1,D,p,rl_motion g part p.coupled,ei,ie⟩
  rintro ⟨_,_,h,_⟩
  exact ob_missed (pp_exact.mp h).1

theorem rl_moving (K : X → X → X → Prop) :
    let A := ob_table K
    cl_datum A ↔ (∃ D x y, ProbeSymmetry (Links A) D ∧ D x y ∧ x≠y) ∧
      ∃ e f o, Agree A (JointRead A e f o) ∧ rl_rule (Links A) e f o := by
  intro A
  apply (rl_only K).trans
  constructor
  · rintro ⟨e,f,o,g,miss,rule⟩
    exact ⟨(rl_motion_iff g (ob_support K) rule).1.mp miss,e,f,o,g,rule⟩
  rintro ⟨move,e,f,o,g,rule⟩
  exact ⟨e,f,o,g,(rl_motion_iff g (ob_support K) rule).1.mpr move,rule⟩

#print axioms rl_motion_iff
#print axioms rl_moving
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
