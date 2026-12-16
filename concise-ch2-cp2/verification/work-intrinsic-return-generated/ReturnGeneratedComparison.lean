import ReturnGeneratedClosure
import ReturnGeneratedCriterion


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}


open Concise.FieldModel
variable {G H : Type} [Base G] [Base H]
variable {P : G → X → Prop} {a₁ a₂ a₃ : G}
open Concise.FieldModel.Ordered

variable {α β γ : series.Limit}

/-- Match two points when they read the same constructed number. -/
def ge_pair (Q : X → X → Prop) (e f o : X) (R : Y → Y → Prop) (E F O : Y)
    (x : X) (y : Y) : Prop := ∃ α, ge_read Q e f o α x ∧ ge_read R E F O α y

theorem ge_pair_match (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) :
    ge_match Q e f o R E F O (ge_pair Q e f o R E F O) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro x y ⟨α,i,j⟩
    exact ⟨(ge_iff h s x).mp ⟨_,i⟩,(ge_iff k t y).mp ⟨_,j⟩⟩
  · intro x c
    obtain ⟨α,i⟩ := (ge_iff h s x).mpr c
    obtain ⟨y,j⟩ := ge_total k t α
    exact ⟨y,α,i,j⟩
  · intro y c
    obtain ⟨α,j⟩ := (ge_iff k t y).mpr c
    obtain ⟨x,i⟩ := ge_total h s α
    exact ⟨x,α,i,j⟩
  · rintro _ _ _ _ _ _ ⟨_,i,u⟩ ⟨_,j,v⟩ ⟨_,l,w⟩
    exact (ge_read_plus_iff h s i j l).trans (ge_read_plus_iff k t u v w).symm
  rintro _ _ _ _ _ _ ⟨_,i,u⟩ ⟨_,j,v⟩ ⟨_,l,w⟩
  exact (ge_read_times_iff h s i j l).trans (ge_read_times_iff k t u v w).symm

/-- Existence and pointwise uniqueness on the entire generated part.
    Both incidence and comparison of norms are consequences. -/
theorem ge_unique (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) :
    ∃ T, ge_match Q e f o R E F O T ∧ T e E ∧ T o O ∧
      (∀ {x i j}, T x i → T x j → i=j) ∧ (∀ {x y i}, T x i → T y i → x=y) ∧
      (∀ {x y i j}, T x i → T y j →
        (Q x y ↔ R i j) ∧ (NormBelow Q e f x y ↔ NormBelow R E F i j)) ∧
      (∀ W, ge_match Q e f o R E F O W → ∀ x y, T x y ↔ W x y) ∧
      (∀ W, cx_fixed Q e f R E F W → ∀ x y, T x y ↔ W x y ∧ cb_constructible Q e f o x) := by
  have m := ge_pair_match h s k t
  obtain ⟨u,v⟩ := ge_match_unit s t m
  exact ⟨_,m,u,v,fun i j => ge_match_single s t m i j,fun i j => ge_match_injective s t m i j,
    fun i j => ⟨ge_match_incidence s t m i j,ge_match_order_iff h s t m i j⟩,
    fun _ w => ge_match_agreement h s t m w,fun _ w => ge_match_restrict h k s t m w⟩

#print axioms ge_pair
#print axioms ge_pair_match
#print axioms ge_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
