import ReturnPointEvaluation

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

variable {M N H J : X → X → Prop}

/-- One incidence detects the name on the reference line. Only
    columns with actual hits need a test. -/
def pt_column (Q : X → X → Prop) (e : X) :=
  ∀ x y t, Aligned Q e x → Aligned Q e y → Q x t → Q y t → x=y

theorem pt_column_iff :
    ls_marked Q e o f M D ↔ pt_local Q e o f M D ∧ pt_column Q e := by
  constructor
  · intro w
    have base := ls_base w
    obtain ⟨_,ne,axis,_⟩ := ent_facts base
    refine ⟨(pt_evaluation_iff.mp w).1,?_⟩
    intro x y t ex ey xt yt
    have rx := co_radial axis ne ex
    have ry := co_radial axis ne ey
    exact w.2.2.2.2.2.2.2.1 ry (sgl_project (sgl_required base) xt yt rx ry)
  rintro ⟨test,pin⟩
  refine pt_evaluation_iff.mpr ⟨test,?_⟩
  obtain ⟨sym,m,oe,q,_,_,split,_⟩ := test
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (split x y h).elim Or.inr (fun b => .inl b.1)⟩
  obtain ⟨k,ke⟩ := (pmx_contact sym step q).1
  intro H J p x y ex ey
  obtain ⟨t,kt⟩ := p.2.1.1 k
  have ek := sym _ _ ke
  exact pin x y t (p.1.aligned ex) (p.1.aligned ey) (p.2.2 ex kt ek) (p.2.2 ey kt ek)

#print axioms pt_column
#print axioms pt_column_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
