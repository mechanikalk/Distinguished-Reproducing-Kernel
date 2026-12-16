import ReturnDiagonalUnit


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

variable {P : X → X → Prop} {L : X → X → X → Prop}

/-- Calibrate one diagonal by its measured labels, without naming their values. -/
theorem dg_one_spread (p : Spine Q e f o) (anc : Anchor Q e)
    (s : Spine P a b c) (other : Anchor P a) (D : X → X → Prop) (x u : X) :
    (∃ z w, Projective.spread Q e true x x z ∧ Projective.spread P a true u u w ∧ D z w) ↔
    D e a := by
  constructor
  · rintro ⟨z,w,h,k,d⟩
    obtain rfl := (dg_diagonal p anc x z).mp h
    obtain rfl := (dg_diagonal s other u w).mp k
    exact d
  exact fun d => ⟨e,a,(dg_diagonal p anc x e).mpr rfl,(dg_diagonal s other u a).mpr rfl,d⟩

/-- A single incident pair gives the same calibration by quadrance. -/
theorem dg_one_quadrance (p : Spine Q e f o) (anc : Anchor Q e)
    (s : Spine P a b c) (other : Anchor P a) (g : Bridge Q P D)
    (dx : D x u) (dy : D y v) (edge : Q x y) :
    (∃ z w, Projective.quadrance Q e true x y z ∧ Projective.quadrance P a true u v w ∧ D z w) ↔
    D e a := by
  have edge' := (g.edge dx dy).mp edge
  constructor
  · rintro ⟨z,w,h,k,d⟩
    obtain rfl := (dg_incident p anc edge z).mp h
    obtain rfl := (dg_incident s other edge' w).mp k
    exact d
  exact fun d => ⟨e,a,(dg_incident p anc edge e).mpr rfl,
    (dg_incident s other edge' a).mpr rfl,d⟩

/-- The two input geometries need only Start. The comparison can move the
    points. A single diagonal reading controls the complete evaluation,
    including all operations, both signs, and their measurement domains. -/
theorem dg_evaluation (h : Start Q e f o) (k : Start P a b c)
    (g : Bridge Q P D) (dx : D x u) :
    let A := Dual Q e true
    let B := Dual P a true
    ((∃ z w, Projective.spread Q e true x x z ∧ Projective.spread P a true u u w ∧ D z w)
      ↔ Corresponds D A B) ∧
    (Corresponds D A B ↔ D e a) ∧
    (Corresponds D A B ↔ CoherentMove D Q P e a A B) ∧
    (∀ z w, Projective.spread Q e true x x z → Projective.spread P a true u u w →
      (D z w ↔ Corresponds D A B)) := by
  intro A B
  have r := sx_table h
  have s := sx_table k
  have full : Corresponds D A B ↔ D e a :=
    ⟨fun d => ((state_iff r s).mp d).2,fun t => carry_full r s g t⟩
  have test := dg_one_spread r.spine r.anchor s.spine s.anchor D x u
  refine ⟨test.trans full.symm,full,(coherent_iff r s).symm,?_⟩
  intro z w hx hu
  refine ⟨fun m => (test.trans full.symm).mp ⟨z,w,hx,hu,m⟩,fun cor => ?_⟩
  obtain ⟨w',dw⟩ := g.left z
  have eq := (dg_diagonal s.spine s.anchor u w').mp ((((coherent_iff r s).mpr cor).2.2.2.2.2.2.2.1 true dx dx dw).mp hx)
  exact (eq.trans ((dg_diagonal s.spine s.anchor u w).mp hu).symm) ▸ dw

#print axioms dg_one_spread
#print axioms dg_one_quadrance
#print axioms dg_evaluation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
