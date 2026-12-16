import LocalPredecessor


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

/-- The known first column supplies addresses. The exceptional
    point's entire row then has the label e. -/
theorem lg_constant (g : OrbitEquation K e f o) (pop : Seed.Populated K)
    (ho : Origin (Links K) o) (addr : ∀ x, Address K e x) : ConstantRow K o e := by
  obtain ⟨_,_,_,_,_,h,t,_,tick,stop,_,track⟩ := g.productive.mp pop
  obtain ⟨w,M,sw,m,me,mh⟩ := tick
  intro x
  apply (g.read o x e).mpr
  refine ⟨addr o,addr x,h,t,e,⟨w,M,sw,m,me,mh⟩,stop,⟨o,M,⟨zero_axis ho,?_⟩,m,me,me⟩,
    joint_track_unit ho (m.along me) track⟩
  exact fun _ _ _ _ _ _ _ => ⟨fun l => (ho _ l).elim,fun l => (ho _ l).elim⟩

/-- The predecessor cell need only have a value. Its value is
    forced to be o. Double negation is used only to rule out the
    alternative supplied by the repeated observations. -/
theorem lg_value (g : OrbitEquation K e f o) (cov : AxisCover K e o)
    (weak : ¬¬ (ReturnsAt K e f o ∧ script_sign_history K))
    (sl : Slide (Links K) f M) (me : M o e) (mo : M x o)
    (cell : K x e z) : z=o := by
  have rad := lg_radial g cell
  apply (cov z ⟨z,rad,fun _ => Iff.rfl⟩).resolve_right
  intro p
  apply weak
  rintro ⟨r,_⟩
  have zo := datum_functional r.datum _ _ _ _ cell (lg_predecessor r sl me mo)
  exact p.live r.active (zo.symm ▸ r.spine.origin)

/-- This completion step requires only addresses and one readable
    cell paired with the marked point. No value is prescribed. -/
theorem lg_close (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (loc : lr_first K e f) (many : ∃ a b : X, a≠b)
    (addr : ∀ x, Address K e x) (sl : Slide (Links K) f M) (me : M o e)
    (mo : M x o) (cell : K x e z) : ReturnsAt K e f o ∧ script_sign_history K := by
  have pop : Seed.Populated K := ⟨_,_,_,cell⟩
  have weak := lg_weak g rep near loc pop many
  have ho : Origin (Links K) o := fun y h => weak (fun d => d.1.spine.origin y h)
  have row := lg_constant g pop ho addr
  have zo := lg_value g (lg_cover rep) weak sl me mo cell
  have hit : Links K e x := .inr ⟨o,e,zo ▸ cell,row⟩
  exact lg_start g rep near loc (g.varies (g.productive.mp pop) many) hit

/-- Only the column at e is required to be populated. The orientation
    and exchange tests are both confined to the neighborhood of e. -/
def lg_column (K : X → X → X → Prop) (e f o : X) :=
  (∃ a b : X, a≠b) ∧ (∀ x, ∃ z, K x e z) ∧ OrbitEquation K e f o ∧
  lg_repeat K e o ∧ lg_near K e ∧ lr_first K e f

theorem lg_column_iff : lg_column K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K := by
  constructor
  · rintro ⟨many,col,g,rep,near,loc⟩
    obtain ⟨a,ea⟩ := col e
    obtain ⟨M,sl,me⟩ := (g.productive.mp ⟨_,_,_,ea⟩).slides
    obtain ⟨x,mo⟩ := sl.onto o
    obtain ⟨z,cell⟩ := col x
    have addr (u : X) : Address K e u := by
      obtain ⟨_,c⟩ := col u
      exact ((g.read _ _ _).mp c).1
    exact lg_close g rep near loc many addr sl me mo cell
  rintro ⟨r,h⟩
  exact ⟨(orbit_reduction.mp r).1,fun x => Escape.table_value r x e,r.2,
    (lg_history r).mpr h,fun x _ => r.rawOrient x,fun x z _ xz => (local_of_swap r.rawSwap).2 x z xz⟩

#print axioms lg_constant
#print axioms lg_value
#print axioms lg_close
#print axioms lg_column
#print axioms lg_column_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
