import ReturnBasisCriterion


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

/-- The same input gives the isolated point, the global angular and square
    laws, and reconstruction of the compact chart from its dual. -/
theorem rb_joint (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x) :
    let A := Dual Q e true
    let B := dc_rebuild Q e
    Origin Q o ∧ (∀ x, rb_still Q x ↔ x=o) ∧ (∀ x, ¬ Q x x) ∧
    sc_repeat Q e o ∧ (∀ x, sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧
    dc_two Q e o ∧ dc_chart A e ∧ Agree A B ∧ Equivalent Q (Links B) ∧ ir_table B := by
  obtain ⟨g,c⟩ := rb_previous h moves
  obtain ⟨_,_,chart,two,agree⟩ := dc_outcome g c
  exact ⟨rb_zero h moves,rb_unique_still h moves,rb_no_loop h moves,
    (ir_shorten g c).2,ir_angular g c,two,chart,agree,dc_exact g c⟩

/-- Both generator signs are tested on the same recovered chart as the
    two product equations and the response. The first Bool selects the
    compact generator, the second the positive form, and the third skew. -/
theorem rb_actions (h : rb_constraints Q e o)
    (gap : ¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) :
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
  obtain ⟨g,c⟩ := rb_at_origin h (rb_zero_of_gap h gap)
  obtain ⟨_,_,Y,L,G,E,F,O,_,_,_,d,_,_,k,_,_,r,hist⟩ := rg_view (dc_exact g c).2
  obtain ⟨law,norm⟩ := (dc_products r).mp hist
  obtain ⟨v,nz,diff,_⟩ := sd_sign_exists r
  exact ⟨Y,L,G,E,F,O,r,d,k,law,fun triv => dc_excludes_real r triv law,
    fun x => (dc_response r x).mp (norm x),⟨v,nz,diff⟩,fun _ live => sd_sign_iff r live⟩

#print axioms rb_joint
#print axioms rb_actions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
