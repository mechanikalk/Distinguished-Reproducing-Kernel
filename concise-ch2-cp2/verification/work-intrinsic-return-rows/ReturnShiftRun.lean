import ReturnShiftMetric
import ReturnShiftCycle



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


variable {L A B : X → X → X → Prop}


/-- The failure to recover the value occurs already at the unit. -/
theorem sh_lost (r : ReturnsAt K e f o) :
    ∃ t, K e e t ∧ ¬ sh_bin K e o e e t ∧ sh_bin K e o e e e ∧ ¬ K e e e := by
  obtain ⟨_,t,_,_,k,_,nz,ne⟩ := sh_three_column r
  exact ⟨t,k,fun b => b.elim (fun u => nz u.2) (fun u => ne u.2),
    .inr ⟨fun v => nz (datum_functional r.datum _ _ _ _ k v),rfl⟩,
    fun v => ne (datum_functional r.datum _ _ _ _ k v)⟩

theorem sh_metric_along (g : Agree A B)
    (q : Agree (ReadQ B) (ReadQ K)) (s : Agree (ReadS B) (ReadS K)) :
    Agree (ReadQ A) (ReadQ K) ∧ Agree (ReadS A) (ReadS K) := by
  have edge : Equivalent (KernelEdges A) (KernelEdges B) := fun x y => g.edges x y
  obtain ⟨l,m⟩ := sh_measure edge (fun x z => forall_congr' fun y => g x y z)
  exact ⟨fun x y z => (l x y z).trans (q x y z),fun x y z => (m x y z).trans (s x y z)⟩

/-- Every finite evaluation by the shift preserves the entire metric,
    even for the binary tables which lose the unit diagonal value. -/
theorem sh_bin_run (du : Partners K L e f o)
    (F : Nat → X → X → X → Prop) (start : Agree (F 0) (sh_bin K e o))
    (step : ∀ n, Agree (F n.succ) (sh_table (F n))) (n : Nat) :
    Agree (sh_table (sh_table (F n))) (F n) ∧ ¬ Agree (sh_table (F n)) (F n) ∧
    Agree (ReadQ (F n)) (ReadQ K) ∧ Agree (ReadS (F n)) (ReadS K) ∧
    (∀ x z, ReadS (F n) x x z ↔ z=e) ∧ ¬ WholeComparison (F n) := by
  obtain ⟨_,_,_,_,ab,ba,ne,_,no,miss⟩ := sh_counter du
  obtain ⟨aq,as',bq,bs⟩ := sh_all_metric du
  obtain ⟨state,twice,once⟩ := sh_period ab ba ne F start step n
  have along (x y z : X) :=
    (step n.succ x y z).trans (sh_congr (step n) x y z)
  refine ⟨fun x y z => (along x y z).symm.trans (twice x y z),
    fun g => once (fun x y z => (step n x y z).trans (g x y z)),?_⟩
  have m : (Agree (ReadQ (F n)) (ReadQ K) ∧ Agree (ReadS (F n)) (ReadS K)) ∧
      ¬ WholeComparison (F n) := by
    rcases state with ⟨a,_⟩|⟨b,_⟩
    · exact ⟨sh_metric_along a aq as',fun h => no (h.congr a)⟩
    exact ⟨sh_metric_along b bq bs,fun h => miss (h.congr b)⟩
  exact ⟨m.1.1,m.1.2,fun x z => (m.1.2 x x z).trans
    ((dg_read (datum_returns_at du.1)).1 x z),m.2⟩

#print axioms sh_lost
#print axioms sh_metric_along
#print axioms sh_bin_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
