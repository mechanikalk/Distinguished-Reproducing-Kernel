import ReturnTransCompare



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


theorem tr_joint_chart (t : Thin Q) (h : tr_joint Q e o M) : tr_chart Q e o M := by
  obtain ⟨g,c⟩ := tr_recover h
  have b := (dg_distinction.mp ⟨t,g,c⟩).1
  exact ⟨g.1,t,g.2.1,h.2.2.1,g.2.2.2.1,sx_fold e b.2.1,b.2.2⟩

/-- In the presence of the stronger return, the opposite choice works
    on the very same relation, with the very same origin and symmetries.
    It reverses every step and changes both tables on the original names. -/
theorem tr_opposite (t : Thin Q) (h : tr_joint Q e o M) :
    ∃ a N, a≠e ∧ tr_joint Q a o N ∧
      (∀ x y z, M x y → N x z → ¬ SameRow Q y z) ∧
      (∀ x y z, M x y → N y z → SameRow Q x z) ∧
      ¬ Agree (Dual Q e true) (Dual Q a true) ∧
      ¬ Agree (Dual Q e false) (Dual Q a false) ∧
      (∀ D, Transport (Dual Q e true) D ↔ Transport (Dual Q a true) D) ∧
      ∃ D, ProbeSymmetry Q D ∧
        CoherentMove D Q Q e a (Dual Q e true) (Dual Q a true) := by
  have g := tr_joint_chart t h
  obtain ⟨f,st⟩ := tr_start g
  have rep := (sc_marked st).mp (tr_recover h).2
  obtain ⟨a,b,sum,_,ne,alt,rep',_,diff,trans,move⟩ := sx_opposite st rep
  obtain ⟨N,j⟩ := tr_joint_of (ir_relax.mp (sc_base_of alt)).2 (sc_cycle_of alt rep')
  have k := tr_joint_chart t j
  have apart (x y z : X) (xy : M x y) (xz : N x z) : ¬ SameRow Q y z :=
    fun eq => ne ((tr_local_unit (tr_weaken g) (tr_weaken k) xy xz).mp eq).symm
  have oe := h.2.2.1.2.1
  have oa := j.2.2.1.2.1
  refine ⟨a,N,ne,j,apart,?_,diff,fun eq => apart o e a oe oa
    ((tr_compare g k oe oa).2.mpr eq),trans,move⟩
  intro x y z xy yz
  have laws := sum_laws (sx_table st).spine
  exact laws.assoc sum ((tr_add g x y).mpr ⟨_,xy,fun _ => Iff.rfl⟩)
    (laws.reversible.zero laws.origin x).1 ((tr_add k y z).mpr ⟨_,yz,fun _ => Iff.rfl⟩)

#print axioms tr_joint_chart
#print axioms tr_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
