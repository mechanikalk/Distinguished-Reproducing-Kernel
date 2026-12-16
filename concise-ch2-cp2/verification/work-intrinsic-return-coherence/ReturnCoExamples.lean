import ReturnCoThermal

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Growth, all uniform line tests and all the 3/2 responses hold.
The target that fails is the additive opposite of the unit. -/
theorem co_real_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o a : X) (M : X → X → Prop),
      ReturnsAt K e f o ∧ Plus (Links K) e f e a o ∧
      ex_shift (Links K) e o M ∧ er_fresh (Links K) e M ∧
      Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ D H J, sc_pair (Links K) D D → sc_pair (Links K) H J → co_overlap (Links K) D H) ∧
      ¬ co_target (Links K) e o a ∧ ¬ ∃ M, co_process (Links K) e o M := by
  obtain ⟨X,K,e,f,o,r,ex,_,heat,_,no,_⟩ := cl_real
  have st := dual_tests_start.mp (links_tests r.datum)
  have p := r.spine
  obtain ⟨a,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
  obtain ⟨M,c⟩ := tr_chart_of st
  have bad : ¬ co_target (Links K) e o a :=
    fun t => no e p.unit ((cl_cycle r p.unit).mpr ((co_negative r neg).mp t))
  exact ⟨X,K,e,f,o,a,M,r,neg,ex_shift_of c.2.2.2.1,er_chart_fresh st c,ex,
    dg_uniform_iff r,heat,fun _ _ _ => co_all_products st,bad,fun h => bad ((co_balance r neg).mp h).1⟩

/-- Conversely a returned chart can have the phase, all comparison
growth above, the sharp decay threshold and all integer responses,
yet no odd-over-even response at the unit. -/
theorem co_skew_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o a i : X) (M : X → X → Prop),
      ReturnsAt K e f o ∧ Plus (Links K) e f e a o ∧
      ex_shift (Links K) e o M ∧ er_fresh (Links K) e M ∧
      Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ D H J, sc_pair (Links K) D D → sc_pair (Links K) H J → co_overlap (Links K) D H) ∧
      co_target (Links K) e o a ∧ AxialPhase (Links K) e f o i ∧
      (∀ n m, Temperature.Decays K e f n m ↔ m < n) ∧
      (∀ x n, ∃ w, Temperature.Response K e f x (n+2) 1 w) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      ¬ ∃ M, co_process (Links K) e o M := by
  obtain ⟨X,K,e,f,o,r,ex,_,_,all,dec,whole,gap,_,_⟩ := cl_skew
  have st := dual_tests_start.mp (links_tests r.datum)
  have p := r.spine
  obtain ⟨a,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
  obtain ⟨M,c⟩ := tr_chart_of st
  have t := (co_negative r neg).mpr ((cl_cycle r p.unit).mp (all e p.unit))
  obtain ⟨i,phase⟩ := co_phase r neg t
  refine ⟨X,K,e,f,o,a,i,M,r,neg,ex_shift_of c.2.2.2.1,er_chart_fresh st c,ex,
    dg_uniform_iff r,fun _ _ _ => co_all_products st,t,phase,dec,whole,gap,?_⟩
  intro h
  obtain ⟨w,u⟩ := ((co_balance r neg).mp h).2 e
  exact gap 1 1 w u

theorem co_missing :
    ∃ (X : Type) (Q : X → X → Prop) (e f o i : X),
      co_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧
      hr_unbounded Q e f ∧ ¬ (hr_hit Q e o ∧ sd_fixed Q e f o) := by
  obtain ⟨X,Q,e,f,o,i,d,h⟩ := lm_missing
  exact ⟨X,Q,e,f,o,i,(co_exact.trans er_exact).mpr d,h⟩

theorem co_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (C : Y → Y → Y → Prop)
      (e f d : X) (E F b : Y),
      co_datum (Links K) ∧ co_datum (Links C) ∧
      rf_solution (Links K) e K (cs_face_other K) ∧
      rf_solution (Links C) E C (cs_face_other C) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C) (cs_face_other C) b := by
  obtain ⟨X,Y,K,C,e,f,d,E,F,b,p,q,h⟩ := lm_examples
  exact ⟨X,Y,K,C,e,f,d,E,F,b,(co_exact.trans er_exact).mpr p,(co_exact.trans er_exact).mpr q,h⟩

#print axioms co_real_gap
#print axioms co_skew_gap
#print axioms co_missing
#print axioms co_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
