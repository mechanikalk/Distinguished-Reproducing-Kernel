import DualChartInverse
import DualChartSigns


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

/-- The common product restrictions coupled with total radial normalization
    recover exactly the simultaneous return condition on an existing chart. -/
theorem dc_products (r : ReturnsAt K e f o) :
    script_sign_history K ↔ (∃ d, ordered_products r.spine d) ∧
      ∀ x, ∃ u, dc_map (Links K) e x u := by
  apply ((script_sign_history_iff r).trans (positive_cycle_iff r)).trans
  exact and_congr (ordered_cycle_products r) (forall_congr' fun x => (dc_response r x).symm)

/-- Every solution of the product identities uses the same phase in all
    directions. The two forms give opposite sign tests on the same pair. -/
theorem dc_actions (r : ReturnsAt K e f o)
    {d : polar_code_carrier (Links K) e × polar_code_carrier (Links K) e →
      polar_code_carrier (Links K) e × polar_code_carrier (Links K) e}
    (law : ordered_products r.spine d) :
    let p := r.spine
    let Z := polar_code_zero p
    let E := polar_code_one (Links K) e
    (∃ i, ordered_phase p i ∧ (∀ v, ordered_eq2 (d v) (ordered_scale p i v)) ∧
      ∀ v x, ordered_eq3 (ordered_compact p (d v) x) (ordered_act p i (ordered_boost p v x))) ∧
    ∀ v, ¬ ordered_eq2 v (Z,Z) →
      (¬ ordered_eq3 (ordered_boost p v (Z,v)) (ordered_compact p v (Z,v))) ∧
      ∀ s t skew : Bool,
        let H := cond t (joint_positive p) (joint_negative p)
        let A := joint_generator p s v
        let x := (Z,v)
        let y := (E,Z,Z)
        polar_code_eq (H (A x) y)
          (cond skew (polar_code_neg p (H x (A y))) (H x (A y))) ↔
          skew = cond s t (!t) := by
  obtain ⟨i,ph,all⟩ := (ordered_products_iff r d).mp law
  exact ⟨⟨i,ph,all,fun v x => ordered_rotate r ph.1 (all v) x⟩,
    fun _ live => ⟨dc_distinct r live,fun s t sk =>
      (dc_sign_from_pair r live s t sk).trans (sd_sign_iff r live s t sk)⟩⟩

#print axioms dc_products
#print axioms dc_actions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
