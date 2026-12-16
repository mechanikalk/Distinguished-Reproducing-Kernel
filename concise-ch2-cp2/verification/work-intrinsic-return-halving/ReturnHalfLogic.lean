import ReturnHalfFrame
import ReturnHalfSearch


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

/-- In the presence of a positive search principle, absence of a
    common bound supplies an individual bounding mark for each scalar. -/
theorem hr_lpo_bound (h : rf_law Q e o) (s : Start Q e f o)
    (nh : hr_unbounded Q e f) (lp : hr_lpo) : hr_bounded Q e f := by
  intro x fx
  obtain ⟨N,seq,_,mark,all,_⟩ := dy_indices s
  let P := fun n => ∃ i, N n i ∧ NormBelow Q e f x i
  have dec (n : Nat) : P n ∨ ¬ P n := by
    obtain ⟨i,ni,pin⟩ := seq n
    rcases lub_decide_le h s fx (mark_fixed s.1.spine (mark n i ni)) with xi|no
    · exact .inl ⟨i,ni,xi⟩
    exact .inr (fun ⟨j,nj,xj⟩ => no (pin j nj ▸ xj))
  rcases lp P dec with no|⟨n,i,ni,xi⟩
  · apply False.elim
    apply nh x fx
    intro i mi
    obtain ⟨n,ni⟩ := all i mi
    exact (lub_total h s fx (mark_fixed s.1.spine mi)).resolve_left (fun xi => no n ⟨i,ni,xi⟩)
  exact ⟨i,mark n i ni,xi⟩

/-- A single fixed radial state together with intersection is precisely
    unique intersection together with witnessed countable search. -/
theorem hr_logic (h : rf_solution Q e K L) :
    (hr_incident Q ∧ Range.Unique K) ↔ (dy_incidence Q ∧ hr_lpo) := by
  obtain ⟨_,_,_,_,_,u⟩ := cx_source h
  constructor
  · rintro ⟨hit,uniq⟩
    exact ⟨(hr_hit_iff h uniq).mp hit,
      hr_search u.2.1 ((hr_on h u).mp hit) ((hr_frame h u).mp uniq)⟩
  rintro ⟨dy,lp⟩
  have d := hr_split.mp ((hr_dy_frame h u).mp dy)
  have bound := hr_lpo_bound u.1 u.2.1 ((hr_single_iff u.1 u.2.1).mp d.2) lp
  exact ⟨(hr_on h u).mpr d.1,(hr_frame h u).mpr (hr_finite_of u.1 u.2.1 bound)⟩

theorem hr_cost_iff (h : rf_solution Q e K L) (law : dy_incidence Q) :
    Range.Unique K ↔ hr_lpo := by
  obtain ⟨_,_,_,_,_,u⟩ := cx_source h
  have hit := (hr_on h u).mpr (hr_split.mp ((hr_dy_frame h u).mp law)).1
  exact ⟨fun uniq => ((hr_logic h).mp ⟨hit,uniq⟩).2,
    fun lp => ((hr_logic h).mpr ⟨law,lp⟩).2⟩

theorem hr_scale_cost (r : ReturnsAt K e f o) (h : rf_solution Q e K L)
    (law : dy_incidence Q) {a b : Nat} (pos : 1 ≤ b) :
    rg_decays K e f a b ↔ hr_lpo ∧ b < a :=
  (rg_sharp r pos).trans (and_congr (hr_cost_iff h law) Iff.rfl)

#print axioms hr_lpo_bound
#print axioms hr_logic
#print axioms hr_cost_iff
#print axioms hr_scale_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
