import ReturnRigidRebuild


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

/-- A missing comparison anywhere in the incidence graph suffices for
    the two product laws and the exact signs of both generator families. -/
theorem rr_actions (h : rb_constraints Q e o) (gap : ¬ Q a b) :
    let B := dc_rebuild Q e
    ∃ (Y : Type) (L : Y → Y → Y → Prop) (G : X → Y → Prop) (E F O : Y)
      (r : ReturnsAt L E F O),
      let p := r.spine
      let Z := polar_code_zero p
      Bridge (Links B) (Links L) G ∧ ir_carry G B L ∧
      (∃ d, ordered_products p d) ∧
      (¬ ∀ i j, Projective.star (Links L) E i j → i=j) ∧
      (∀ x, ∃ w, Temperature.Response L E F x 3 2 w) ∧
      (∃ v, (¬ ordered_eq2 v (Z,Z)) ∧
        ¬ ordered_eq3 (ordered_boost p v (Z,v)) (ordered_compact p v (Z,v))) ∧
      ∀ v, ¬ ordered_eq2 v (Z,Z) → ∀ s t skew : Bool,
        let H := cond t (joint_positive p) (joint_negative p)
        let A := joint_generator p s v
        (∀ x y, polar_code_eq (H (A x) y)
          (cond skew (polar_code_neg p (H x (A y))) (H x (A y)))) ↔
          skew = cond s t (!t) := by
  have neq := (rr_distinct h).mp (fun full => gap (full a b))
  exact rb_actions h ((rb_gap h).1.mpr (rr_moves h neq))

/-- The recording includes the input, the recovery equivalence, the
    strict extension criterion and the recording rule itself. -/
theorem rr_fold (h : rb_constraints Q e o) (neq : e≠o) (n : Nat) :
    let B := dc_rebuild Q e
    fold_record B n (rr_datum Q ∧ rb_constraints Q e o ∧ e≠o ∧
      Origin Q o ∧ (∀ x, rb_still Q x ↔ x=o) ∧
      dc_two Q e o ∧ Agree (Dual Q e true) B ∧ Equivalent Q (Links B) ∧ ir_table B ∧
      (rr_datum Q ↔ ∃ a, Equivalent Q (Links (dc_rebuild Q a)) ∧ ir_table (dc_rebuild Q a)) ∧
      ((¬ ∀ x y, Q x y) ↔ ∃ S : Nat → X → Prop, S 0 o ∧ ∀ i,
        (∀ x, S i x → S (i+1) x) ∧ ∃ y t, S (i+1) y ∧ Q y t ∧ ∀ x, S i x → ¬ Q x t) ∧
      (∀ m : Nat, ∀ P : Prop, fold_record B m P ↔ P)) := by
  obtain ⟨z,fix,_,_,_,two,_,agree,l,k⟩ := rb_joint h (rr_moves h neq)
  exact (ir_fold k n _).mpr ⟨⟨(rr_distinct h).mpr neq,e,o,h⟩,h,neq,z,fix,two,agree,l,k,
    rr_binary,rr_extension h,ir_fold k⟩

/-- A closed example with repeated names, a unique stationary point,
    two phases and a separate observable for each step of the return. -/
theorem rr_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let B := dc_rebuild Q e
      rr_datum Q ∧ rb_constraints Q e o ∧ ¬ Thin Q ∧ e≠o ∧
      (∀ x, rb_still Q x ↔ x=o) ∧ dc_two Q e o ∧
      Agree (Dual Q e true) B ∧ ir_table B ∧
      (∀ n, fold_record B n (rr_datum Q ∧ Origin Q o ∧ ir_table B)) ∧
      ∀ n, ∃ x y t, rr_trace B o n x ∧ rr_trace B o (n+1) y ∧
        Growth.Seen B (Growth.Stage B (n+1)) x x y ∧ Q y t ∧
        (∀ a, Growth.Stage B n a → ¬ Q a t) ∧
        (∀ m z, rr_trace B o m z → (Q z t ↔ m=n+1)) := by
  obtain ⟨X,Q,e,o,g,c,bad,_⟩ := ir_example
  obtain ⟨h,neq⟩ := rr_marked.mpr ⟨g,c⟩
  have p : rr_datum Q := rr_equiv.mpr ⟨e,o,g,c⟩
  obtain ⟨z,fix,_,_,_,two,_,agree,_,k⟩ := rb_joint h (rr_moves h neq)
  exact ⟨X,Q,e,o,p,h,bad,neq,fix,two,agree,k,
    fun n => (ir_fold k n _).mpr ⟨p,z,k⟩,fun n => (rr_history h neq n).2⟩

#print axioms rr_actions
#print axioms rr_fold
#print axioms rr_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
