import ReturnExcBound
import ReturnExcProjection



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


/-- Every three entries contain two with identical incidence rows. -/
def ex_few (Q : X → X → Prop) (A : X → Prop) :=
  ∀ x y z, A x → A y → A z → SameRow Q x y ∨ SameRow Q x z ∨ SameRow Q y z

theorem ex_pull (sym : ∀ x y, Q x y → Q y x) (m : Generation.Parallel Q M)
    {A B : X → Prop} (few : ex_few Q B) (go : ∀ x y, M x y → A x → B y) :
    ex_few Q A := by
  intro a b c ha hb hc
  obtain ⟨u,au⟩ := m.total a
  obtain ⟨v,bv⟩ := m.total b
  obtain ⟨w,cw⟩ := m.total c
  have r : Generation.Parallel Q (fun x y => M y x) :=
    ⟨m.onto,m.total,fun n l s => (m.compare n l s).symm⟩
  rcases few u v w (go _ _ au ha) (go _ _ bv hb) (go _ _ cw hc) with eq|eq|eq
  · exact .inl (dc_parallel_row sym r au bv eq)
  · exact .inr (.inl (dc_parallel_row sym r au cw eq))
  exact .inr (.inr (dc_parallel_row sym r bv cw eq))

/-- The two row bound passes to e by one inverse shift. If o has a
    loop, it passes to o by a second inverse shift. -/
theorem ex_neighbors (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (axis : ∀ x, Radial Q e x → x=e ∨ x=o) (ret : sx_return Q e)
    (d : Bridge Q Q D) (ef : D e f) (q : sx_quiet Q e f) (ee : Q e e)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) :
    ex_few Q (Q e) ∧ (Q o o → ex_few Q (Q o)) := by
  have ne := ex_live_e sym step
  obtain ⟨_,g,bound⟩ := ex_quiet_bound sym ne axis ret d ef q
  have off : ex_few Q (sx_quiet Q e) := by
    intro x y z a b c
    obtain ⟨u,xu,p⟩ := bound x a
    obtain ⟨v,yv,r⟩ := bound y b
    obtain ⟨w,zw,s⟩ := bound z c
    exact ex_three g xu yv zw p r s
  have few : ex_few Q (Q e) := ex_pull sym step.1 off fun x y xy ex =>
    ((ex_contact sym step ret).2 x y xy).mp (sym _ _ ex)
  refine ⟨few,fun oo => ex_pull sym step.1 few ?_⟩
  intro x y xy ox
  have same : Same Q e o x := by
    intro a ra
    rcases axis a ra with eq|eq
    · subst a
      exact ⟨fun h => (miss ⟨o,sym _ _ h,oo⟩).elim,
        fun h => (miss ⟨x,sym _ _ h,ox⟩).elim⟩
    subst a
    exact ⟨fun _ => sym _ _ ox,fun _ => oo⟩
  exact sym _ _ (((step.1.compare ne step.2.1 xy).mp same e (.inl rfl)).mp ee)

#print axioms ex_few
#print axioms ex_pull
#print axioms ex_neighbors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
