import ThermalRatioAdjacent
import ThermalSingleFirst
import ThermalEntropyAdjacent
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

/-- A shell test on arbitrary collections, its exact update, and the
    independent recognition of one evaluation by the two ratios and
    by the direct entropy intervals. -/
theorem thermal_successor_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      (∀ E' h q t, RadialCell Q e o h q t →
        (SingleBlank Q e o L E' q ↔ ∃ x m, RadiusPeak Q e o E' x m ∧
          ro_positive Q e o m ∧ am_mul Q e o m t e ∧
          ∀ y, E' y → ap_value Q e o y y m → SameRow Q y x)) ∧
      (∀ q, (∃ E', SingleBlank Q e o L E' q) ↔ ro_positive Q e o q ∧ ro_less Q e o q e) ∧
      (∀ E' q, SingleBlank Q e o L E' q →
        let W' := RetainedRows Q e o K L E'
        ∃ x m d n u p c t y, RadiusPeak Q e o E' x m ∧
          K x x d ∧ MatchedRows Q e o K L E' y ∧ L y y d ∧
          RadiusPeak Q e o W' d n ∧ ro_less Q e o m n ∧
          (∀ a, E' a → ¬ SameRow Q d a) ∧
          NearestContact Q e o W' u p ∧ Q d u ∧
          hs_cube Q e o q u ∧ am_mul Q e o u u p ∧ IntrinsicSum Q e p c ∧
          am_mul Q e o c t p ∧ RadialCell Q e o c t p ∧ ro_positive Q e o t ∧ ro_less Q e o t q ∧
          SingleBlank Q e o L W' t ∧ SingleBlank Q e o L (K x x) t ∧
          SingleBlank Q e o L (L y y) t ∧
          (∀ a, E' a → ¬ K x x a) ∧
          (∀ a, E' a → ¬ L y y a) ∧
          (∀ b, SingleBlank Q e o L W' b ↔ am_mul Q e o c b p) ∧
          ∀ V' : X → Prop, (∀ a, V' a → W' a) →
            (∀ b z, BlankOn Q e o L V' b z → SameRow Q t b ∨ ro_less Q e o t b) ∧
            (SingleBlank Q e o L V' t ↔ ∃ a, V' a ∧ SameRow Q a d) ∧
            ((∃ a, V' a ∧ SameRow Q a d) → ∀ b, SingleBlank Q e o L V' b ↔ SameRow Q b t)) ∧
      (∀ E' q t, SingleBlank Q e o L E' q →
        (SingleBlank Q e o L (RetainedRows Q e o K L E') t ↔
          ∃ u p c, hs_cube Q e o q u ∧ am_mul Q e o u u p ∧ RadialCell Q e o c t p)) ∧
      (∀ h t b, RadialCell Q e o h t b →
        ((∃ E' q, SingleBlank Q e o L E' q ∧ SingleBlank Q e o L (RetainedRows Q e o K L E') t) ↔
          ∃ q u, ro_positive Q e o q ∧ ro_less Q e o q e ∧
            hs_cube Q e o q u ∧ am_mul Q e o u u b)) ∧
      (∀ E' V' a b t, SingleBlank Q e o L E' a → SingleBlank Q e o L V' b →
        SingleBlank Q e o L (RetainedRows Q e o K L E') t →
        SingleBlank Q e o L (RetainedRows Q e o K L V') t → SameRow Q a b) ∧
      (∀ q, ¬ SingleBlank Q e o L (SameRow Q o) q) ∧
      (∃ a, RadialCell Q e o r a e ∧ IntrinsicSum Q a a e ∧
        SingleBlank Q e o L (RetainedRows Q e o K L (SameRow Q o)) a ∧
        ∀ V' q t, SingleBlank Q e o L V' q →
          SingleBlank Q e o L (RetainedRows Q e o K L V') t → ro_less Q e o t a) ∧
      rc_count Q e o e ∧ ¬ SameRow Q e o ∧ rc_count Q e o r ∧ ¬ SameRow Q r o ∧
      (∀ i, rc_count Q e o i → ¬ SameRow Q i o →
        ∃ E' x z m p T S A N U V l h, RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h) ∧
      ∀ i E' x z m p T S A N U V l h, RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h →
      ∀ j H' y v n q T' S' A' N' U' V' l' h', RetainedObservation Q e o K L r s k j H' y v n q T' S' A' N' U' V' l' h' →
        (IntrinsicSum Q i e j ↔
          ∃ a u b, IntrinsicSum Q S S a ∧ hs_cube Q e o a u ∧
            am_mul Q e o u u b ∧ am_mul Q e o b T' S') ∧
        (IntrinsicSum Q i e j ↔ ro_less Q e o h l' ∧
          ∀ b W' x₁ z₁ m₁ p₁ T₁ S₁ A₁ N₁ U₁ V₁ l₁ h₁,
            RetainedObservation Q e o K L r s k b W' x₁ z₁ m₁ p₁ T₁ S₁ A₁ N₁ U₁ V₁ l₁ h₁ →
            ¬ (ro_less Q e o h l₁ ∧ ro_less Q e o h₁ l')) ∧
        (IntrinsicSum Q i e j → EntropyBand Q e o A N l h ∧ EntropyBand Q e o A' N' l' h' ∧
          ro_less Q e o h l' ∧ ro_less Q e o T T' ∧ ro_less Q e o S' S ∧
          ro_less Q e o U U' ∧ ro_less Q e o V V')
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_,_⟩ := all e ee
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
  obtain ⟨initial,half⟩ := thermal_single_first w ee kc lp two
  refine ⟨r,s,k,two,three,five,
    fun E' _ _ _ cell => thermal_single_peak_iff w ee kc lp two E' cell,
    fun q => (thermal_single_domain w ee kc lp two q).1,
    fun _ _ one => thermal_blank_successor w ee kc lp two one,
    fun _ _ t one => thermal_single_equation w ee kc lp two one t,
    fun _ _ _ shell => thermal_predecessor_test w ee kc lp two shell,
    ?_,initial,half,count_one w,am_one_live w,rc_succ (count_one w) two,pr.2,
    fun _ ci ni => thermal_observation_exists w ee kc lp two three five ci ni,?_⟩
  · intro E' V' a b t one other left right
    have pa := ((thermal_single_domain w ee kc lp two a).1.mp ⟨E',one⟩).1
    have pb := ((thermal_single_domain w ee kc lp two b).1.mp ⟨V',other⟩).1
    exact thermal_previous_unique w pa pb ((thermal_single_equation w ee kc lp two one t).mp left)
      ((thermal_single_equation w ee kc lp two other t).mp right)
  intro i E' x z m p T S A N U V l h first j H' y v n q T' S' A' N' U' V' l' h' other
  refine ⟨thermal_ratio_adjacent w ee kc lp two three five first other,
    thermal_entropy_adjacent w ee kc lp two three five four nine first other,?_⟩
  intro ij
  obtain ⟨_,_,_,_,_,_,_,_,_,band⟩ := thermal_observation_read w ee kc lp two three five first
  obtain ⟨_,_,_,_,_,_,_,_,_,band'⟩ := thermal_observation_read w ee kc lp two three five other
  obtain ⟨_,_,_,gap,_,tt,ss,uu,vv⟩ :=
    thermal_observation_growth w ee kc lp two three five four nine first other (roc_next w ij)
  exact ⟨band,band',gap,tt,ss,uu,vv⟩

#print axioms thermal_successor_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
