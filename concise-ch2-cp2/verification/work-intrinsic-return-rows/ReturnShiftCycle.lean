import ReturnShiftSymmetry
import ReturnShiftUnmarked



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


/-- Any iteration of the rule alternates. The initial orientation need
    not be known, and successive tables need agree only entry by entry. -/
theorem sh_period (g : Agree (sh_table K) L) (h : Agree (sh_table L) K)
    (diff : ¬ Agree K L) (F : Nat → X → X → X → Prop)
    (start : Agree (F 0) K)
    (step : ∀ n, Agree (F n.succ) (sh_table (F n))) (n : Nat) :
    ((Agree (F n) K ∧ Agree (F n.succ) L) ∨ (Agree (F n) L ∧ Agree (F n.succ) K)) ∧
    Agree (F n.succ.succ) (F n) ∧ ¬ Agree (F n.succ) (F n) := by
  have next {i} {A B : X → X → X → Prop} (k : Agree (F i) A) (w : Agree (sh_table A) B) :
      Agree (F i.succ) B := fun a b c =>
    (step i a b c).trans ((sh_congr k a b c).trans (w a b c))
  have state (i : Nat) :
      (Agree (F i) K ∧ Agree (F i.succ) L) ∨ (Agree (F i) L ∧ Agree (F i.succ) K) := by
    induction i with
    | zero => exact .inl ⟨start,next start g⟩
    | succ i ih =>
      rcases ih with ⟨_,v⟩|⟨_,v⟩
      · exact .inr ⟨v,next v h⟩
      exact .inl ⟨v,next v g⟩
  refine ⟨state n,?_⟩
  rcases state n with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨fun a b c => (next v h a b c).trans (u a b c).symm,
      fun eq => diff (fun a b c => (u a b c).symm.trans ((eq a b c).symm.trans (v a b c)))⟩
  exact ⟨fun a b c => (next v g a b c).trans (u a b c).symm,
    fun eq => diff (fun a b c => (v a b c).symm.trans ((eq a b c).trans (u a b c)))⟩

/-- The shifted table has precisely the same admissible changes of
    names and the same intrinsic sum. Both signs recover one another. -/
theorem sh_cycle (du : Partners K L e f o) :
    Agree (sh_table K) L ∧ Agree (sh_table L) K ∧
    Agree (sh_table (sh_table K)) K ∧ Agree (sh_table (sh_table L)) L ∧
    ¬ Agree K L ∧ (∀ D, Corresponds D K K ↔ Corresponds D L L) ∧
    (∀ x y z, IntrinsicSum (Links K) x y z ↔ IntrinsicSum (Links L) x y z) ∧
    ConstantRow K o e ∧ ConstantRow L o e := by
  have r := datum_returns_at du.1
  have h := (sh_choose r).mp du
  exact ⟨fun x y z => (h x y z).symm,sh_reverse du,(sh_involution r).1,
    fun x y z => (sh_congr (sh_reverse du) x y z).trans (h x y z).symm,
    du.separate,fun _ => sh_symmetry du,fun x y z => (sh_sum du x y z).symm,
    r.1.1,(sh_const du).mpr ⟨rfl,rfl⟩⟩

#print axioms sh_period
#print axioms sh_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
