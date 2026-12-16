import ReturnCalHistory
import ReturnCalBranch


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

/-- The same test supplies a self-adjoint and a skew-adjoint product
    for both recovered forms, with a common phase for every direction. -/
theorem ca_products (r : ReturnsAt K e f o) (h : ca_sentence K) :
    let p := r.spine
    let neg := polar_code_neg p
    let eq := polar_code_eq
    ∃ I, ordered_phase p I ∧ ¬ eq (polar_code_star p I) I ∧
      ordered_products p (ordered_scale p I) ∧
      ∀ v,
        let B := ordered_boost p v
        let C := ordered_compact p
        let S := fun x => B (B x)
        let A := fun x => C (ordered_scale p I v) (C v x)
        (∀ x, ordered_eq3 (A (S x)) (S (A x)) ∧
          ordered_eq3 (A (A x)) (ordered_act p (neg (polar_code_one (Links K) e)) (S (S x)))) ∧
        ∀ t : Bool, let H := cond t (joint_positive p) (joint_negative p)
          ∀ x y, eq (H (S x) y) (H x (S y)) ∧ eq (H (A x) y) (neg (H x (A y))) := by
  intro p neg eq
  obtain ⟨⟨x,grow⟩,_⟩ := (ordered_thermal_iff r).mp ((ca_law r).mp (ca_force r h))
  obtain ⟨I,ph,ne,_,prod,all⟩ := mi_operators r ⟨x,(mi_grow_iff r).mpr grow⟩
  exact ⟨I,ph,ne,prod,fun v => ⟨(all v).1,(all v).2.1⟩⟩

/-- Supply the geometric return first. Nothing about the number of
    bisector witnesses is used to record the equivalences themselves. -/
theorem ca_record (r : ReturnsAt K e f o) (n : Nat) :
    let R := fold_record K n
    R (ReturnsAt K e f o ∧ IntrinsicChart K e f o ∧ PointLogic K) ∧
    R (∀ a, dg_uniform K a ↔ a=e) ∧
    R (∀ x, (∃ y t, ca_leg K o x y t) ↔ ∃ w, Temperature.Response K e f x 3 2 w) ∧
    R (ir_datum (Links K) ↔ ca_sentence K) ∧
    R (ca_sentence K ↔ ∀ x, x≠o → ∃ t q, ∀ S : X → Prop, Batch S →
      ∃ y, (∀ z, S z → ¬ SameRow (Links K) y z) ∧
        ∀ L, dg_run K L → L y x t ∧ L y y t ∧ ReadQ L o y q ∧ ReadQ L y x q) ∧
    R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P) := by
  intro R
  have put := fold_write r n
  exact ⟨put _ ⟨r,r.source.intrinsic_chart,r.source.point_logic⟩,put _ (dg_uniform_iff r),
    put _ (ca_point r),put _ (ca_datum r),put _ (ca_history r),(fold_rules r n).1⟩

/-- From the earlier unmarked datum recover both signs, the test,
    the response at all points and the extension rule in the same record. -/
theorem ca_solution (h : Thin (Links K) ∧ ir_table K) :
    ∃ e f o, let L := Dual (Links K) e false
      ∀ n, fold_record K n (ReturnsAt K e f o ∧ Partners K L e f o ∧
        IntrinsicChart K e f o ∧ PointLogic K ∧ ca_sentence K ∧
        (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
        (∀ x, x≠o → ∀ S : X → Prop, Batch S →
          ∃ y t, ca_leg K o x y t ∧ ∀ z, S z → ¬ SameRow (Links K) y z) ∧
        (Thin (Links K) ∧ ir_table K ↔ WholeComparison K ∧ ca_sentence K) ∧
        (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P)) := by
  obtain ⟨w,c⟩ := ca_table.mp h
  obtain ⟨e,f,o,r⟩ := comparison_one.mp w
  have heat := ((positive_cycle_iff r).mp ((script_sign_history_iff r).mp
    ((cl_iff r).mp (ca_force r c)))).2
  exact ⟨e,f,o,fun n => fold_write r n _ ⟨r,nx_partner r,r.source.intrinsic_chart,
    r.source.point_logic,c,heat,(ca_extend r).mp c,ca_table,ir_fold h.2⟩⟩

#print axioms ca_products
#print axioms ca_record
#print axioms ca_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
