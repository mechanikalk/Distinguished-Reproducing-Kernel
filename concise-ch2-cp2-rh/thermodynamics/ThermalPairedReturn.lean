import ThermalPairUnion
import ThermalPairObserved
import ThermalPairFresh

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

/-- The two tables alone recover every reached row. Their least
    nonempty closed collection is a fixed point. The stages from
    the unit retain every answer and realize the two thermal readings. -/
theorem thermal_paired_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let F := PairedOutputs Q e o K L
    let C' := CellOutputs Q e o K L
    let H' := ReachedRows Q e o K L
    let result :=
      ∃ r s k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      (∀ U' : X → Prop, (∃ x, U' x) → ∀ z, SameRow Q e z → F U' z) ∧
      (¬ F (SameRow Q e) o) ∧
      (∀ U' : X → Prop, U' e →
        (∃ u v t x y, MatchedRows Q e o K L (F U') u ∧ MatchedRows Q e o K L (F U') v ∧
          MatchedRows Q e o K L (F U') t ∧ L u v x ∧ L u t y ∧ K x y o) ∧
        (∀ z, SameRow Q o z → F (F (F U')) z) ∧
        ∀ z, F (F (F U')) z ↔ C' (C' (C' U')) z) ∧
      H' e ∧ (∀ z, F H' z ↔ H' z) ∧
      (∀ U' : X → Prop, (∃ x, U' x) → (∀ z, F U' z → U' z) → ∀ z, H' z → U' z) ∧
      (∀ z, H' z ↔ ∃ n U', PairedAfter Q e o K L n U' ∧ U' z) ∧
      (∀ n, rc_count Q e o n → ∃ U', PairedAfter Q e o K L n U') ∧
      ∀ n U', PairedAfter Q e o K L n U' →
        (∀ z, U' z → TableLabels K L z) ∧
        (let V' := F U'
        (∀ z, U' z → V' z) ∧
        (∀ t, (∃ a, U' a ∧ LabelMate K L e a t) → ∃ a, V' a ∧ LabelMate K L e a t) ∧
        ∃ x m d s h t, RadiusPeak Q e o U' x m ∧ K x x d ∧
          (∃ u, MatchedRows Q e o K L U' u ∧ L u u d) ∧
          IntrinsicSum Q e m h ∧ hs_cube Q e o h d ∧ am_mul Q e o d d s ∧
          RadiusPeak Q e o V' d s ∧ ro_less Q e o m s ∧ (∀ z, U' z → ¬ SameRow Q d z) ∧
          TableLabels K L t ∧ LabelMate K L e d t ∧ ¬ ∃ a, U' a ∧ LabelMate K L e a t) ∧
        ∃ i j E' W' x z m p T S A N U V l h y v b q T' S' A' N' U₁ U₂ l' h' a g B t,
          IntrinsicSum Q n e i ∧ IntrinsicSum Q i e j ∧
          (∀ z, E' z ↔ U' z ∨ SameRow Q o z) ∧ (∀ z, W' z ↔ F U' z ∨ SameRow Q o z) ∧
          RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h ∧
          RetainedObservation Q e o K L r s k j W' y v b q T' S' A' N' U₁ U₂ l' h' ∧
          IntrinsicSum Q S S a ∧ IntrinsicSum Q S' S' t ∧
          SingleBlank Q e o L U' a ∧ SingleBlank Q e o L (F U') t ∧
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
  intro F C' H' result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨s,three⟩ := add r e
  obtain ⟨k,five⟩ := add r s
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨_,four,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) r
  obtain ⟨_,nine,_⟩ := am_total w (am_star_axis w (ro_self w ps.1)) s
  obtain ⟨he,fixed,least⟩ := thermal_pair_least w ee kc lp
  refine ⟨r,s,k,two,three,five,?_,(thermal_output_seed w ee kc lp).2.2,?_,he,fixed,least,
    thermal_pair_union w ee kc lp,fun _ => thermal_pair_after _ _,?_⟩
  · rintro U' ⟨x,ux⟩
    exact thermal_pair_unit w kc lp ux
  · intro U' unit
    obtain ⟨witness,zero⟩ := thermal_pair_blank w ee kc lp unit
    exact ⟨witness,zero,thermal_pair_agree w ee kc lp unit⟩
  intro n U' run
  exact ⟨thermal_pair_labels w kc run,thermal_pair_new_test w ee kc lp run,
    thermal_pair_observed w ee kc lp two three five four nine run⟩

#print axioms thermal_paired_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
