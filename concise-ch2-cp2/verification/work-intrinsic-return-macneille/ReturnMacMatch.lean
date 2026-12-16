import ReturnMacSumTwin
import ReturnMacNeg
import ReturnMacRootTwin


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

theorem mc_neg_move (h : rf_law Q e o) (s : Start Q e f o) (k : rf_law R E O)
    (t : Start R E F O) (bd' : hr_bounded R E F) (m : ge_match Q e f o R E F O T)
    (v : mc_state R E F V) (w : mc_twin T U V) (i : T x I) :
    mc_neg Q e f o U x → mc_neg R E F O V I := by
  rintro ⟨b,ub,xb⟩
  obtain ⟨J,bj⟩ := m.2.1 b (cb_neg (m.1 i).1 xb)
  refine ⟨J,(mc_lower_probes k t bd' v).mp ?_,
    (m.2.2.2.1 i bj (ge_match_unit s t m).2).mp xb⟩
  refine ⟨cb_real t (m.1 bj).2,?_⟩
  rintro y ⟨cy,vy⟩
  obtain ⟨z,zy⟩ := m.2.2.1 y cy
  exact ge_match_order h s t m zy bj (ub.2 z ((w z y zy).mpr vy))

theorem mc_neg_twin (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T)
    (u : mc_state Q e f U) (v : mc_state R E F V) (w : mc_twin T U V) :
    mc_twin T (mc_neg Q e f o U) (mc_neg R E F O V) :=
  fun _ _ i => ⟨mc_neg_move h s k t bd' m v w i,
    mc_neg_move k t h s bd (cx_reverse m) u (mc_flip w) i⟩

/-- Across any two bounded frames there is a unique matching of
    generated probes. It relates every state to exactly one state
    on the other side, with equality expressed by all memberships. -/
theorem mc_common (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F) :
    ∃ T, ge_match Q e f o R E F O T ∧ T o O ∧ T e E ∧
      (∀ G, ge_match Q e f o R E F O G → ∀ x y, T x y ↔ G x y) ∧
      (∀ U, mc_state Q e f U → ∃ V, mc_state R E F V ∧ mc_twin T U V ∧
        ∀ W, mc_state R E F W → mc_twin T U W → ∀ y, W y ↔ V y) ∧
      (∀ V, mc_state R E F V → ∃ U, mc_state Q e f U ∧ mc_twin T U V ∧
        ∀ W, mc_state Q e f W → mc_twin T W V → ∀ x, W x ↔ U x) ∧
      (∀ U V A B, mc_state Q e f U → mc_state R E F V → mc_state Q e f A → mc_state R E F B →
        mc_twin T U V → mc_twin T A B →
        ((∀ x, U x → A x) ↔ (∀ y, V y → B y)) ∧
        mc_twin T (mc_sum Q e f U A) (mc_sum R E F V B) ∧
        mc_twin T (mc_neg Q e f o U) (mc_neg R E F O V)) ∧
      ∀ U V A B, mc_pos Q e f o U → mc_pos R E F O V → mc_pos Q e f o A → mc_pos R E F O B →
        mc_cubes Q e f o U A → mc_cubes R E F O V B → (mc_twin T U V ↔ mc_twin T A B) := by
  have m := ge_pair_match h s k t
  obtain ⟨unit,zero⟩ := ge_match_unit s t m
  refine ⟨_,m,zero,unit,fun _ n => ge_match_agreement h s t m n,
    fun _ a => mc_send h s bd k t bd' m a,?_,?_,
    fun _ _ _ _ => mc_cubic_twin h s bd k t bd' m⟩
  · intro V v
    obtain ⟨A,a,va,pin⟩ := mc_send k t bd' h s bd (cx_reverse m) v
    exact ⟨A,a,mc_flip va,fun _ w wv => pin _ w (mc_flip wv)⟩
  intro U V A B u v a b uv ab
  exact ⟨mc_preserves h s bd k t bd' m u v a b uv ab,
    mc_sum_twin h s bd k t bd' m u v a b uv ab,mc_neg_twin h s bd k t bd' m u v uv⟩

#print axioms mc_neg_move
#print axioms mc_neg_twin
#print axioms mc_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
