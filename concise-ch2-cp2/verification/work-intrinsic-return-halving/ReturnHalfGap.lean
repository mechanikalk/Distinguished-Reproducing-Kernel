import ReturnHalfTrials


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
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- The compact radial fixed state is unique and the thermal
    threshold holds at all represented scales. A single family
    admits persistent replies to all finite requests, yet excludes
    every proposed global reading by one of its intervals. -/
def hr_gap (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop) :=
  cu_history K L e f o S ∧ Range.Unique K ∧
    (∀ a b : Nat, 1 ≤ b → (rg_decays K e f a b ↔ b < a)) ∧
    hr_single (Links K) e o ∧ hr_finite (Links K) e o ∧
    ¬ hr_incident (Links K) ∧ ¬ hr_return K L e o ∧
    ∃ D, dy_chain (Links K) e o D ∧ hr_local K L e D ∧ hr_trials K L e o S D ∧
      ∀ c, ∃ a b, D a b ∧ ¬ dy_in (Links K) e a b c

theorem hr_failure {S : Nat → X → Prop} (j : cu_history K L e f o S)
    (bound : hr_bounded (Links K) e f) (listed : hr_listed X) :
    hr_gap K L e f o S := by
  have law := j.2.1
  have s := j.2.2.1
  have h := j.2.2.2.1
  have uniq := (hr_fixed_iff law s j.1).mpr bound
  have u : cx_frame K e (Links K) e f o := ⟨law,s,Eq,bridge_identity _,rfl⟩
  obtain ⟨D,d,live,miss⟩ := hr_miss_all law s listed
  have local' := hr_local_of h law s bound d live
  have none (c : X) (mc : dy_common (Links K) e D c) : False := by
    obtain ⟨a,b,ab,no⟩ := miss c
    exact no (mc a b ab)
  refine ⟨j,uniq,?_,hr_single_of law s (hr_bound_excludes s bound),
    hr_finite_of law s bound,?_,?_,D,d,local',hr_history j bound d live,miss⟩
  · intro a b pos
    exact (rg_sharp j.1 pos).trans ⟨And.right,fun lt => ⟨uniq,lt⟩⟩
  · intro full
    obtain ⟨c,mc⟩ := (hr_on h u).mp full D d
    exact none c mc
  intro full
  obtain ⟨c,_,_,_,_,mc⟩ := full D d local'
  exact none c mc

#print axioms hr_gap
#print axioms hr_failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
