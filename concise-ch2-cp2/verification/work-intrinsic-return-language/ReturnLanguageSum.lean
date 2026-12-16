import ReturnFocusLiteral
import ReturnFocusModels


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

open NativeIncidencePlane (AddPoint)

/-- A grid only has to give a total addition compatible with
    comparisons, with an identity at each empty row. -/
def ptl_sum (Q : X → X → Prop) (e x y z : X) :=
  ∃ f,
    let T := AddPoint Q e f
    (∀ a b, ∃ c, T a b c) ∧
    (∀ u, Origin Q u → ∀ a, T u a a ∧ T a u a) ∧
    (∀ k a u b v c w, ¬ Origin Q k → Same Q k a u → Same Q k b v →
      T a b c → T u v w → Same Q k c w) ∧ T x y z

theorem ptl_sum_iff (h : fc_basis Q e o) (x y z : X) :
    ptl_sum Q e x y z ↔ IntrinsicSum Q x y z := by
  constructor
  · rintro ⟨f,t,zero,m,r⟩
    exact ⟨AddPoint Q e f,⟨t,fun s => zero _ s,fun n => m _ _ _ _ _ _ _ n⟩,r⟩
  intro sum
  obtain ⟨g,c⟩ := fc_iff.mp h
  obtain ⟨Y,R,G,E,F,O,d,_,de,_,st,_⟩ := ir_solve g c
  obtain ⟨f,df⟩ := d.right F
  have p := (start_iff.mp st).realizes.spine
  have ad := (sum_laws p).reversible.toProbeSum
  have chart {a b c : X} {u v w : Y} (da : G a u) (db : G b v) (dc : G c w) :
      AddPoint Q e f a b c ↔ IntrinsicSum R u v w :=
    Iff.trans ⟨fc_add d de df da db dc,fc_add d.flip de df da db dc⟩
      (p.incidence.intrinsic_sum p.moves _ _ _)
  refine ⟨f,?_,?_,?_,?_⟩
  · intro a b
    obtain ⟨u,da⟩ := d.left a
    obtain ⟨v,db⟩ := d.left b
    obtain ⟨w,sw⟩ := ad.total u v
    obtain ⟨t,dt⟩ := d.right w
    exact ⟨t,(chart da db dt).mpr sw⟩
  · intro u zero a
    obtain ⟨_,du⟩ := d.left u
    obtain ⟨_,da⟩ := d.left a
    have iden := ad.zero ((d.origin du).mp zero)
    exact ⟨(chart du da da).mpr (iden _).1,(chart da du da).mpr (iden _).2⟩
  · intro k a u b v t w live au bv ab uv
    obtain ⟨_,dk⟩ := d.left k
    obtain ⟨_,da⟩ := d.left a
    obtain ⟨_,du⟩ := d.left u
    obtain ⟨_,db⟩ := d.left b
    obtain ⟨_,dv⟩ := d.left v
    obtain ⟨_,dt⟩ := d.left t
    obtain ⟨_,dw⟩ := d.left w
    exact (ir_same d dk dt dw).mpr (ad.compatible (fun t => live ((d.origin dk).mpr t))
      (d.same dk da du au) (d.same dk db dv bv) ((chart da db dt).mp ab) ((chart du dv dw).mp uv))
  obtain ⟨_,dx⟩ := d.left x
  obtain ⟨_,dy⟩ := d.left y
  obtain ⟨_,dz⟩ := d.left z
  exact (chart dx dy dz).mpr ((ir_carry_sum d dx dy dz).mp sum)

#print axioms ptl_sum
#print axioms ptl_sum_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
