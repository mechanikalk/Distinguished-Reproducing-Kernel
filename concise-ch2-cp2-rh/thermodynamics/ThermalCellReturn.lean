import ThermalOutputNewTest
import ThermalOutputObserved
import RHPolarSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Starting from the unit, all earlier rows reappear as actual
    cell outputs. A double test recovers each collection and the
    returned cells realize both successive thermal measurements. -/
theorem thermal_cell_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      (∀ a b, LabelMate K L e a b ↔ Q a b ∨ (Origin Q a ∧ Origin Q b)) ∧
      (∀ x, TableLabels K L x → ∃ t, TableLabels K L t ∧ LabelMate K L e x t) ∧
      (∀ x y, TableLabels K L x → TableLabels K L y →
        (SameRow Q x y ↔ ∃ t, TableLabels K L t ∧ LabelMate K L e x t ∧ LabelMate K L e t y)) ∧
      (∀ R' : X → X → Prop,
        (∀ a b, TableLabels K L a → TableLabels K L b → R' a b → R' b a) →
        (∀ a b, TableLabels K L a → TableLabels K L b → Q a b → R' a b) →
        (∀ a b c, TableLabels K L a → TableLabels K L b → TableLabels K L c →
          R' a b → R' a c → SameRow Q b c) →
        (∀ a, TableLabels K L a → ∃ b, TableLabels K L b ∧ R' a b) →
        ∀ x y, TableLabels K L x → TableLabels K L y →
          (LabelMate K L e x y ↔ ∃ z, TableLabels K L z ∧ R' x z ∧ SameRow Q z y)) ∧
      (∀ U' : X → Prop, (∀ a, U' a → TableLabels K L a) →
        (∀ x, TableLabels K L x →
          (((¬ Origin Q x) ∧ ∃ y, U' y ∧ SameRow Q x y) ↔
            ∃ t, TableLabels K L t ∧ Q x t ∧ ∃ y, U' y ∧ Q y t) ∧
          ((∃ y, U' y ∧ SameRow Q x y) ↔
            ∃ t, TableLabels K L t ∧ LabelMate K L e x t ∧ ∃ y, U' y ∧ LabelMate K L e y t)) ∧
        ∀ V' : X → Prop, (∀ a, V' a → TableLabels K L a) →
          ((∀ x, U' x → ∃ y, V' y ∧ SameRow Q x y) ↔
            ∀ t, TableLabels K L t → (∃ x, U' x ∧ LabelMate K L e x t) →
              ∃ y, V' y ∧ LabelMate K L e y t)) ∧
      (∃ d u v m, K e e d ∧ L u u d ∧ L v v d ∧
        MatchedRows Q e o K L (SameRow Q e) u ∧ MatchedRows Q e o K L (SameRow Q e) v ∧
        ro_positive Q e o m ∧ ap_value Q e o u u m ∧ ap_value Q e o v v m ∧
        ap_value Q e o u v o ∧ ¬ SameRow Q u v ∧ L u v e) ∧
      (∀ z, SameRow Q o z → CellOutputs Q e o K L (SameRow Q e) z) ∧
      (¬ PairedOutputs Q e o K L (SameRow Q e) o) ∧
      (∀ n, rc_count Q e o n → ∃ U', OutputAfter Q e o K L n U') ∧
      (∀ n j W', RetentionAfter Q e o K L (SameRow Q o) j W' → IntrinsicSum Q n e j →
        rc_count Q e o n → ∃ U', OutputAfter Q e o K L n U' ∧
          (∀ z, W' z ↔ U' z ∨ SameRow Q o z) ∧
          (∀ z, RetainedRows Q e o K L W' z ↔ CellOutputs Q e o K L U' z) ∧
          ∀ V' : X → Prop, (∀ z, W' z ↔ V' z ∨ SameRow Q o z) →
            ∀ z, RetainedRows Q e o K L W' z ↔ PairedOutputs Q e o K L V' z ∨ L e e z) ∧
      ∀ n U', OutputAfter Q e o K L n U' →
        (∀ z, U' z → TableLabels K L z) ∧
        (let V' := CellOutputs Q e o K L U'
        (∀ z, U' z → V' z) ∧
        (∀ t, (∃ a, U' a ∧ LabelMate K L e a t) → ∃ a, V' a ∧ LabelMate K L e a t) ∧
        ∃ x m d s h t, RadiusPeak Q e o U' x m ∧ K x x d ∧
          (∃ u, MatchedRows Q e o K L U' u ∧ L u u d) ∧
          IntrinsicSum Q e m h ∧ hs_cube Q e o h d ∧ am_mul Q e o d d s ∧
          RadiusPeak Q e o V' d s ∧ ro_less Q e o m s ∧ (∀ z, U' z → ¬ SameRow Q d z) ∧
          TableLabels K L t ∧ LabelMate K L e d t ∧ ¬ ∃ a, U' a ∧ LabelMate K L e a t) ∧
        ∃ i j E' H' x z m p T S A N U V l h y v b q T' S' A' N' U₁ U₂ l' h' a g B t,
          IntrinsicSum Q n e i ∧ IntrinsicSum Q i e j ∧
          (∀ z, E' z ↔ U' z ∨ SameRow Q o z) ∧ (∀ z, H' z ↔ CellOutputs Q e o K L U' z) ∧
          RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h ∧
          RetainedObservation Q e o K L r s k j H' y v b q T' S' A' N' U₁ U₂ l' h' ∧
          IntrinsicSum Q S S a ∧ IntrinsicSum Q S' S' t ∧
          SingleBlank Q e o L U' a ∧ SingleBlank Q e o L (CellOutputs Q e o K L U') t ∧
          SingleBlank Q e o L (PairedOutputs Q e o K L U') t ∧
          hs_cube Q e o a g ∧ am_mul Q e o g g B ∧ am_mul Q e o B T' S' ∧
          EntropyBand Q e o A N l h ∧ EntropyBand Q e o A' N' l' h' ∧ ro_less Q e o h l' ∧
          ro_less Q e o T T' ∧ ro_less Q e o S' S ∧ ro_less Q e o U U₁ ∧ ro_less Q e o V U₂
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨s,three⟩ := add r e
  obtain ⟨k,five⟩ := add r s
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨_,four,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) r
  obtain ⟨_,nine,_⟩ := am_total w (am_star_axis w (ro_self w ps.1)) s
  obtain ⟨_,blank,missing⟩ := thermal_output_seed w ee kc lp
  refine ⟨r,s,k,two,three,five,
    fun _ _ => thermal_mate_read w ee kc lp,fun _ => thermal_mate_total w ee kc lp,
    fun _ _ => thermal_mate_twice w ee kc lp,
    fun _ sym ext unique total _ _ => thermal_mate_unique w ee kc lp sym ext unique total,
    ?_,thermal_output_frame w kc lp,blank,missing,fun _ => thermal_output_after _ _,
    fun _ _ _ => thermal_output_readback w ee kc lp,?_⟩
  · intro U' labels
    exact ⟨fun x hx => ⟨thermal_mate_raw w ee kc lp labels hx,thermal_mate_recover w ee kc lp labels hx⟩,
      fun _ => thermal_mate_preserve w ee kc lp labels⟩
  intro n U' run
  exact ⟨thermal_output_labels w kc run,thermal_output_new_test w ee kc lp run,
    thermal_output_observed w ee kc lp two three five four nine run⟩

#print axioms thermal_cell_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
