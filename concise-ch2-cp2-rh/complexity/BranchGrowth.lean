import BranchTables
import BranchComposition

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- The count, the table transition, and the comparison by the
    diagonal all refer to the same action on the same unit. -/
theorem branch_growth (w : rw_marked Q e o f M D P) (ee : Q e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    ∃ t, IntrinsicSum Q e e t ∧
      let stage := fun d x (T : X → X → Prop) =>
        SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
      let returns := fun x T =>
        (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
        ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
          (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)
      (∀ x T, stage e x T ↔ SameViews Q T ∧ ∀ i, T e i ↔ Q x i) ∧
      (∀ x, Contact.A Q e x → ¬ Origin Q x → ∀ T, stage t x T ↔ returns x T) ∧
      (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ x T,
        stage m x T ↔ SameViews Q T ∧ stage d x (ReadThrough Q T T)) ∧
      (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ x R,
        stage d x R ↔ ∃ T, stage m x T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j) ∧
      rc_count Q e o o ∧
      ∀ n, rc_count Q e o n → ∃ d, rpow_at Q e o t n d ∧
        rc_count Q e o d ∧ ¬ SameRow Q d o ∧
        (∀ m, rpow_at Q e o t n m → SameRow Q m d) ∧
        (∃ j m, IntrinsicSum Q n e j ∧ rc_count Q e o j ∧ ro_less Q e o n j ∧
          rpow_at Q e o t j m ∧ IntrinsicSum Q d d m ∧ ro_less Q e o d m) ∧
        (∀ a b x y p q u v, Aligned Q e a → Aligned Q e b →
           rpow_at Q e o a d x → rpow_at Q e o b d y →
           ap_value Q e o a a p → ap_value Q e o b b q →
           ap_value Q e o x x u → ap_value Q e o y y v →
           (SameRow Q p q ↔ SameRow Q u v)) ∧
        (∀ a x, Aligned Q e a → rpow_at Q e o a d x → (Q a a ↔ Q x x)) ∧
        ∀ x, Contact.A Q e x → ¬ Origin Q x →
          (∃ T, stage d x T) ∧
          ∃ I : X → (X → X → Prop) → Prop,
            (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ T, I i T) ∧
            (∀ T, stage d x T ↔ ∃ i, I i T) ∧
            ∀ i T, I i T → rc_count Q e o i ∧ ro_less Q e o i d ∧
              ∀ j U, I j U → (SameRow Q i j ↔ ∀ s t, T s t ↔ U s t) := by
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine ⟨t,two,?_⟩
  intro stage returns
  obtain ⟨base,localTest,step⟩ := branch_feedback w two
  obtain ⟨extend,path⟩ := branch_path w ee two supply
  refine ⟨base,localTest,step,extend,rc_null am_refl,?_⟩
  intro n hn
  obtain ⟨d,_,power,only⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hn
  obtain ⟨hd,live,_⟩ := branch_count w two power
  obtain ⟨j,next⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨m,prod,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) d
  have dd := ad_right w (an_group w) two am_one_left am_one_left prod
  have lt := (roc_gap w hd (branch_add w hd hd dd)).mpr ⟨d,hd,live,dd⟩
  refine ⟨d,power,hd,live,only,⟨j,m,next,rc_succ hn next,roc_next w next,
    rpow_succ power next prod,dd,lt⟩,branch_diagonal w two power,
    fun _ _ => branch_self w ee two power,?_⟩
  intro x axis hx
  exact ⟨path n d power x axis hx,branch_tables w two power axis hx⟩

#print axioms branch_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
