import RelationalExamples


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

/-- Record both the input and its recovery rule, the finite
    readback law itself, and the paired phase in the original
    table. There is no assumption that recording implies truth. -/
theorem rl_record (n : Nat) :
    let R := fold_record K n
    ((∀ x, ob_occurs K x) ∧ rl_input K) ↔
      R (∀ x, ob_occurs K x) ∧ R (rl_input K) ∧
      R (cl_datum K ↔ (∀ x, ob_occurs K x) ∧ rl_input K) ∧
      R (∃ e f o, pp_input K e f o) ∧
      R (∃ D x y, Transport K D ∧ D x y ∧ D y x ∧ x≠y) ∧
      R (∃ y v, SameProbes (Links K) y y v y ∧ ¬ SameRow (Links K) v y ∧ st_turn K y v) ∧
      R (∀ S : X → Prop, (∀ x, st_step K S x ↔ S x) ↔ (∀ a, S a → ∀ x, S x)) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P) := by
  intro R
  constructor
  · intro h
    have d := rl_iff.mpr h
    obtain ⟨e,_,_,r⟩ := comparison_one.mp d.1
    have put := fold_write r n
    obtain ⟨v,sv,fresh,_⟩ := st_one r e
    have test := (st_test_iff r r.active sv fresh).mpr (cl_exact.mp d).2
    have turn := ((st_thermal r r.active sv fresh).mp test).1
    obtain ⟨ne,D,m,ef,fe⟩ := ob_exchange r
    exact ⟨put _ h.1,put _ h.2,put _ rl_iff,put _ (cl_unmarked.mp d),
      put _ ⟨D,_,_,m,ef,fe,ne⟩,put _ ⟨e,v,sv,fresh,turn⟩,put _ (fun _ => st_fixed d.1),(fold_rules r n).1⟩
  exact fun h => ⟨fold_read n _ h.1,fold_read n _ h.2.1⟩

/-- A closed witness to the unmarked conditions, simultaneous
    reversal and response tests and records at every finite depth. -/
theorem rl_exists :
    ∃ (X : Type) (K : X → X → X → Prop), (∀ x, ob_occurs K x) ∧ rl_input K ∧
      (∀ n, fold_record K n (rl_input K)) ∧
      ∃ e f o, Agree K (JointRead K e f o) ∧ ¬ K e e e ∧ rl_rule (Links K) e f o ∧
        ∃ v, SameProbes (Links K) e e v e ∧ ¬ SameRow (Links K) v e ∧
          st_turn K e v ∧ ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
            Temperature.Response K e f x (n+n+1) (m+m) w := by
  obtain ⟨X,K,d,_⟩ := cl_exists
  obtain ⟨e,f,o,input⟩ := cl_unmarked.mp d
  have r := (pp_exact.mp input).1
  have rep := rl_round_of r ((lg_history r).mpr (pp_exact.mp input).2)
  have h := rl_iff.mp d
  obtain ⟨v,sv,fresh,_⟩ := st_one r e
  have test := (st_test_iff r r.active sv fresh).mpr (cl_exact.mp d).2
  exact ⟨X,K,h.1,h.2,fun n => ((rl_record n).mp h).2.1,
    e,f,o,r.read,ob_missed r,⟨rep,rl_patch_of r⟩,v,sv,fresh,(st_thermal r r.active sv fresh).mp test⟩

#print axioms rl_record
#print axioms rl_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
