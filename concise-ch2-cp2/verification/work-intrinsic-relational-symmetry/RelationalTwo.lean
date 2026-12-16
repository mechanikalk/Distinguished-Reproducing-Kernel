import RelationalOnce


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

local notation "L" => Links K

/-- After one application is available the second can be tested
    by existence alone, in one order. Its exactness follows. -/
theorem rl_history (r : ReturnsAt K e f o) :
    rl_round L e o ↔ script_sign_history K := by
  constructor
  · intro rep
    exact (script_sign_history_iff r).mpr ((script_sign_squares_iff r).mpr
      (pr_arithmetic r.spine (rl_roots rep r.spine.origin)).2)
  exact fun h => rl_round_of r ((lg_history r).mpr h)

theorem rl_split (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (test : rl_patch L e f) :
    rl_round L e o ↔ rl_once L e o ∧ pr_repeat L e := by
  constructor
  · intro rep
    obtain ⟨_,_,_,_,h⟩ := rl_selected g part miss ⟨rep,test⟩
    have r := (pp_exact.mp h).1
    exact ⟨rl_once_of r,rl_roots rep r.spine.origin⟩
  rintro ⟨one,weak⟩
  obtain ⟨_,_,_,r⟩ := rl_one_return g part miss one test
  exact (rl_history r).mpr ((script_sign_history_iff r).mpr
    ((script_sign_squares_iff r).mpr (pr_arithmetic r.spine weak).2))

/-- At the recovered representative the difference between single
    and repeated motion is exactly a simultaneous condition. -/
theorem rl_two (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (one : rl_once L e o) (test : rl_patch L e f) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o ∧ Abelian L e i ∧
      (rl_round L e o ↔ cl_datum K) ∧
      (rl_round L e o ↔ ∀ x, Radial L e x → ∃ y, Times L e i y y x) ∧
      ∃ v, SameProbes L e e v e ∧ ¬ SameRow L v e ∧
        (rl_round L e o ↔ st_turn K e v ∧
          ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
            Temperature.Response K e i x (n+n+1) (m+m) w) := by
  obtain ⟨_,i,pi,r⟩ := rl_one_return g part miss one test
  have history := rl_history r
  have full := history.trans (cl_iff r).symm
  obtain ⟨v,sv,fresh,_⟩ := st_one r e
  refine ⟨i,pi,r,rl_once_commute r.spine one,full.trans ?_,
    history.trans ((script_sign_history_iff r).trans (script_sign_squares_iff r)),v,sv,fresh,
    full.trans ((st_test_iff r r.active sv fresh).symm.trans (st_thermal r r.active sv fresh))⟩
  exact ⟨fun h => cl_exact.mpr ⟨datum_full r.datum,h⟩,fun d => (cl_exact.mp d).2⟩

#print axioms rl_history
#print axioms rl_split
#print axioms rl_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
