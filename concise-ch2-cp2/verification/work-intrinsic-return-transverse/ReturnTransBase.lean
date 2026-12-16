import ReturnKeepLoop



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


/-- One parallel motion. At a single transverse point two successive
    positions have a common contact. The final alternative asks for a
    positive contact on one side of each step. -/
def tr_step (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  Generation.Parallel Q M ∧ M o e ∧
  (∃ f u v, sx_quiet Q e f ∧ M u v ∧ Q u f ∧ Q v f) ∧
  ∀ x y, M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t

/-- Neither a chosen predecessor nor its calibration is supplied. -/
theorem tr_calibrate (zero : Origin Q o) (step : tr_step Q e o M) :
    ∃ a, M a o ∧ Q a e := by
  obtain ⟨a,ao⟩ := step.1.onto o
  exact ⟨a,ao,(step.2.2.2 _ _ ao).resolve_right fun ⟨t,_,ot⟩ => zero t ot⟩

theorem tr_live (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) : ¬ Origin Q e := by
  obtain ⟨a,_,ae⟩ := tr_calibrate zero step
  exact fun z => z a (sym _ _ ae)

/-- The contact alternative used by the earlier geometric base is
    forced by the displacement. -/
theorem tr_resolve (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y := by
  have ne := tr_live sym zero step
  obtain ⟨a,ao,ae⟩ := tr_calibrate zero step
  obtain ⟨x,xy⟩ := step.1.onto y
  rcases step.2.2.2 x y xy with xe|hit
  · have s := (step.1.compare ne xy ao).mp (rb_shift_meet sym xe ae)
    exact .inr fun t rt q => zero t ((s t rt).mp q)
  exact .inl hit

theorem tr_self (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) : ¬ sx_quiet Q e e := by
  have ne := tr_live sym zero step
  obtain ⟨a,ao,ae⟩ := tr_calibrate zero step
  intro quiet
  have same : Same Q e o e := fun t rt =>
    ⟨fun h => (zero t h).elim,fun h => (quiet t rt h).elim⟩
  exact zero e (((step.1.compare ne ao step.2.1).mpr same e (.inl rfl)).mp ae)

theorem tr_move (s : Equivalent Q (Links K)) (step : tr_step Q e o M) :
    tr_step (Links K) e o M := by
  obtain ⟨m,oe,⟨f,u,v,q,uv,uf,vf⟩,test⟩ := step
  refine ⟨parallel_under s m,oe,⟨f,u,v,(sc_transfer s).mp q,uv,(s u f).mp uf,
    (s v f).mp vf⟩,?_⟩
  intro x y xy
  exact (test _ _ xy).imp (s _ _).mp fun ⟨t,r,h⟩ => ⟨t,(s.radial _ _).mp r,(s _ _).mp h⟩

#print axioms tr_step
#print axioms tr_calibrate
#print axioms tr_live
#print axioms tr_resolve
#print axioms tr_self
#print axioms tr_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
