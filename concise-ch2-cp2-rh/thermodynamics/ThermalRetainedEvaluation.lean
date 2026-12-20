import ThermalRetentionExample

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

/-- Exact return permits a stationary reading. Retaining the outputs
    of both matched tables is a distinct operation with a forced peak
    on each repetition. The input contains neither an evolution nor a
    requirement that any collection must grow. -/
theorem thermal_retained_evaluation (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := (SameViews Q Q ∧ ∀ S, SameViews Q S → ∀ i j,
        S i j ↔ ReadThrough Q Q (ReadThrough Q S Q) i j) ∧
      TableAction K (SameRow Q) ∧ TableAction L (SameRow Q) ∧
      (∀ U' : X → Prop, (∀ F : (X → Prop) → Prop, (∀ a, F (SameRow Q a)) →
          (∀ U a, F U → F (fun y => U y ∨ SameRow Q a y)) →
          (∀ U V, F U → (∀ y, U y ↔ V y) → F V) → F U') →
        ∃ x r, RadiusPeak Q e o U' x r) ∧
      (∀ U' x r, RadiusPeak Q e o U' x r →
        ∃ d s h c, K x x d ∧ (∃ u, MatchedRows Q e o K L U' u ∧ L u u d) ∧
          IntrinsicSum Q e r h ∧ am_mul Q e o h h c ∧ am_mul Q e o h c d ∧
          am_mul Q e o d d s ∧ ro_less Q e o r s ∧ RadialLe Q e o h s ∧
          RadiusPeak Q e o (RetainedRows Q e o K L U') d s ∧
          (∀ z, U' z → ¬ SameRow Q d z) ∧
          (∀ a t, RetainedRows Q e o K L U' a → ap_value Q e o a a t →
            (SameRow Q t s ↔ SameRow Q a d)) ∧
          ∀ u v a, ((U' u ∧ U' v ∧ K u v a) ∨
            (MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v a)) →
            SameRow Q a d → SameRow Q u v) ∧
      (∀ (U' : X → Prop) n, rc_count Q e o n →
        ∃ V', RetentionAfter Q e o K L U' n V' ∧
          ∀ j W', RetentionAfter Q e o K L U' j W' → SameRow Q n j →
            ∀ z, V' z ↔ W' z) ∧
      (∀ U' x r n V', RadiusPeak Q e o U' x r → RetentionAfter Q e o K L U' n V' →
        (∀ z, U' z → V' z) ∧
        ∃ y s a, RadiusPeak Q e o V' y s ∧
          IntrinsicSum Q r n a ∧ RadialLe Q e o a s ∧
          (rc_count Q e o r → rc_count Q e o s) ∧
          (¬ SameRow Q n o → ro_less Q e o r s ∧
            (∀ z, U' z → ¬ SameRow Q y z) ∧
            (∃ u, K u u y) ∧
            ∀ R, (TableAction K R ∨ TableAction L R) → ∀ z, U' z → ¬ R z y)) ∧
      ((∀ m, ro_positive Q e o m →
        ∃ n V' y s, RetentionAfter Q e o K L (SameRow Q o) n V' ∧
          V' y ∧ ap_value Q e o y y s ∧ ro_less Q e o m s) ↔
        ∀ m, ro_positive Q e o m → ∃ n, rc_count Q e o n ∧ ro_less Q e o m n) ∧
      (let U' := RetainedRows Q e o K L (SameRow Q o)
      let V' := RetainedRows Q e o K L U'
      K o o e ∧ RadiusPeak Q e o U' e e ∧
      ∃ d s h c, K e e d ∧ (∃ u, MatchedRows Q e o K L U' u ∧ L u u d) ∧
        IntrinsicSum Q e e h ∧ am_mul Q e o h h c ∧ am_mul Q e o h c d ∧
        am_mul Q e o d d s ∧ ro_less Q e o e s ∧ RadiusPeak Q e o V' d s ∧
        ∀ z, U' z → ¬ SameRow Q d z)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have g : TableAction _ (SameRow Q) := hs_pair_to_action w k' l'
    (fun x => ⟨x,am_refl⟩) am_trans (fun a b h => ap_compat w h a b am_refl)
  refine ⟨⟨views_self Q,?_⟩,g,(hs_same_group sol _).2.mp g,thermal_finite_peak w,
    fun _ _ _ peak => thermal_retained_peak w k' l' peak,?_,?_,
    thermal_retention_cofinal w k' l',thermal_retention_example w k' l'⟩
  · intro S s i j
    have prod := views_product (bare_symmetric given.2.1) s (views_self Q)
    exact ((views_left_unit i j _ prod).trans (views_right_unit s i j)).symm
  · intro U' n cn
    suffices test : ∀ K L : X → X → X → Prop,
        ∃ V', RetentionAfter Q e o K L U' n V' ∧
          ∀ j W', RetentionAfter Q e o K L U' j W' → SameRow Q n j →
            ∀ z, V' z ↔ W' z from test _ _
    intro K L
    obtain ⟨V',run⟩ := thermal_retention_exists K L U' cn
    exact ⟨V',run,thermal_retention_unique w run⟩
  intro U' x r n V' peak run
  obtain ⟨keep,y,s,a,top,ra,le,cnt,more⟩ := thermal_retention_growth w k' l' peak run
  refine ⟨keep,y,s,a,top,ra,le,cnt,?_⟩
  intro live
  obtain ⟨rs,fresh,hit⟩ := more live
  exact ⟨rs,fresh,hit,fun _ act => thermal_beyond_action w k' l' sol peak top.2.1 rs act⟩

#print axioms thermal_retained_evaluation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
