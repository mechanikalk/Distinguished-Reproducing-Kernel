import ReturnGeoDatum
import ReturnGeoPhase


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

/-- The one-point tests supply the two operators and their joint measurements.
    No test on scalar arithmetic, signs, phases or products is an input. -/
theorem ge_actions (datum : ge_datum Q) :
    ∃ e, let B := dc_rebuild Q e
    ∃ (Y : Type) (L : Y → Y → Y → Prop) (G : X → Y → Prop) (E F O : Y)
      (r : ReturnsAt L E F O),
      let p := r.spine
      let Z := polar_code_zero p
      Bridge (Links B) (Links L) G ∧ ir_carry G B L ∧
      (∃ d, ordered_products p d ∧
        let u := d (polar_code_one (Links L) E,Z)
        ge_samples p u ∧ ¬ ordered_eq2 u (Z,Z) ∧ ordered_phase p u.1 ∧
        (∀ v, ordered_eq2 (d v) (ordered_scale p u.1 v)) ∧
        (∀ b, ordered_phase p b ↔ polar_code_eq b u.1 ∨ polar_code_eq b (polar_code_neg p u.1)) ∧
        ∀ v x y,
          let A := fun z => ordered_compact p (d v) (ordered_boost p v z)
          let P := joint_positive p
          let H := joint_negative p
          polar_code_eq (P (A x) y) (polar_code_neg p (P x (A y))) ∧
          polar_code_eq (H (A x) y) (polar_code_neg p (H x (A y)))) ∧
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
  obtain ⟨e,o,g,c⟩ := ge_equiv.mp datum
  obtain ⟨h,neq⟩ := rr_marked.mpr ⟨g,c⟩
  obtain ⟨Y,L,G,E,F,O,r,b,carry,⟨d,good⟩,rest⟩ := rr_actions h (g.2.1 o)
  exact ⟨e,Y,L,G,E,F,O,r,b,carry,⟨d,good,ge_selected r good⟩,rest⟩

/-- The recovered rule, the input and the resulting table can be
    recorded at each finite depth of that same table. -/
theorem ge_fold (datum : ge_datum Q) :
    ∃ e o, let B := dc_rebuild Q e
    ∀ n, fold_record B n (ge_datum Q ∧ rb_constraints Q e o ∧ e≠o ∧
      Origin Q o ∧ (∀ x, rb_still Q x ↔ x=o) ∧
      dc_two Q e o ∧ Agree (Dual Q e true) B ∧ Equivalent Q (Links B) ∧ ir_table B ∧
      (ge_datum Q ↔ ∃ a, Equivalent Q (Links (dc_rebuild Q a)) ∧ ir_table (dc_rebuild Q a)) ∧
      (∀ m : Nat, ∀ P : Prop, fold_record B m P ↔ P)) := by
  obtain ⟨e,o,g,c⟩ := ge_equiv.mp datum
  obtain ⟨h,neq⟩ := rr_marked.mpr ⟨g,c⟩
  obtain ⟨z,fix,_,_,_,two,_,agree,l,k⟩ := rb_joint h (rr_moves h neq)
  exact ⟨e,o,fun n => (ir_fold k n _).mpr ⟨datum,h,neq,z,fix,two,agree,l,k,ge_binary,ir_fold k⟩⟩

/-- A closed example with repeated names, a unique stationary point,
    two phases and a separate observable for each step of the return. -/
theorem ge_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let B := dc_rebuild Q e
      ge_datum Q ∧ rb_constraints Q e o ∧ ¬ Thin Q ∧ e≠o ∧
      (∀ x, rb_still Q x ↔ x=o) ∧ dc_two Q e o ∧
      Agree (Dual Q e true) B ∧ ir_table B ∧
      (∀ n, fold_record B n (ge_datum Q ∧ Origin Q o ∧ ir_table B)) ∧
      ∀ n, ∃ x y t, rr_trace B o n x ∧ rr_trace B o (n+1) y ∧
        Growth.Seen B (Growth.Stage B (n+1)) x x y ∧ Q y t ∧
        (∀ a, Growth.Stage B n a → ¬ Q a t) ∧
        (∀ m z, rr_trace B o m z → (Q z t ↔ m=n+1)) := by
  obtain ⟨X,Q,e,o,g,c,bad,_⟩ := ir_example
  obtain ⟨h,neq⟩ := rr_marked.mpr ⟨g,c⟩
  have p : ge_datum Q := ge_equiv.mpr ⟨e,o,g,c⟩
  obtain ⟨z,fix,_,_,_,two,_,agree,_,k⟩ := rb_joint h (rr_moves h neq)
  exact ⟨X,Q,e,o,p,h,bad,neq,fix,two,agree,k,
    fun n => (ir_fold k n _).mpr ⟨p,z,k⟩,fun n => (rr_history h neq n).2⟩

/-- Closed existence with both generator signs, a nontrivial
    involution, a shared phase and the mixed skew laws. -/
theorem ge_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e : X)
      (Y : Type) (L : Y → Y → Y → Prop) (G : X → Y → Prop) (E F O : Y)
      (r : ReturnsAt L E F O),
      let p := r.spine
      let P := joint_positive p
      let H := joint_negative p
      let Z := polar_code_zero p
      let B := ordered_boost p
      let C := ordered_compact p
      let neg := polar_code_neg p
      ge_datum Q ∧ ir_carry G (dc_rebuild Q e) L ∧
      (∃ a, ¬ polar_code_eq (polar_code_star p a) a) ∧
      ∃ d, ordered_products p d ∧
        (∀ v x y, let A := fun z => C (d v) (B v z)
          polar_code_eq (P (A x) y) (neg (P x (A y))) ∧
          polar_code_eq (H (A x) y) (neg (H x (A y)))) ∧
        ∃ v, ¬ ordered_eq2 v (Z,Z) ∧
          ¬ ordered_eq3 (B v (Z,v)) (C v (Z,v)) ∧
          (∀ x y, polar_code_eq (P (B v x) y) (P x (B v y))) ∧
          (∀ x y, polar_code_eq (P (C v x) y) (neg (P x (C v y)))) ∧
          (∀ x y, polar_code_eq (H (B v x) y) (neg (H x (B v y)))) ∧
          (∀ x y, polar_code_eq (H (C v x) y) (H x (C v y))) := by
  obtain ⟨X,Q,_,_,datum,_⟩ := ge_example
  obtain ⟨e,Y,L,G,E,F,O,r,_,carry,⟨d,good,test,nz,_,_,_,both⟩,_,_,⟨v,live,diff⟩,sign⟩ :=
    ge_actions datum
  have law := sign v live
  exact ⟨X,Q,e,Y,L,G,E,F,O,r,datum,carry,(ge_nonreal r).mp ⟨_,test,nz⟩,
    d,good,both,v,live,diff,(law false true false).mpr rfl,(law true true true).mpr rfl,
    (law false false true).mpr rfl,(law true false false).mpr rfl⟩

#print axioms ge_actions
#print axioms ge_fold
#print axioms ge_example
#print axioms ge_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
