import AbcNormLaws
import AbcDistinctLaws
import AbcRaisedLaws
import AbcLateLaws
import AbcQuietLaws
import AbcCensusLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q : X → X → Prop}

/-- Uniform boundedness remains open. The estimates concern restricted families. -/
def AbcResult (Q : X → X → Prop) (e o : X) : Prop :=
  AbcRadicalLaws Q e o ∧ AbcSupportLaws Q e o ∧ AbcPointLaws Q e o ∧ AbcGapLaws Q e o ∧
  AbcMotionLaws Q e o ∧ AbcSecondLaws Q e o ∧ AbcRightLaws Q e o ∧
  AbcNormLaws Q e o ∧ AbcFaceLaws Q e o ∧ AbcDistinctLaws Q e o ∧ AbcChainLaws Q e o ∧
  AbcFreshLaws Q e o ∧ AbcMassLaws Q e o ∧ AbcMomentLaws Q e o ∧ AbcSlopeLaws Q e o ∧ AbcOutputLaws Q e o ∧
  AbcSliceLaws Q e o ∧ AbcRaisedLaws Q e o ∧ AbcSpacingLaws Q e o ∧ AbcOccurrenceLaws Q e o ∧ AbcOccurrenceRange Q e o ∧ AbcSmoothLaws Q e o ∧ AbcParcelLaws Q e o ∧ AbcLiftLaws Q e o ∧ AbcFoldLaws Q e o ∧ AbcDirectLaws Q e o ∧ AbcWindowLaws Q e o ∧ AbcBandLaws Q e o ∧ AbcCommonLaws Q e o ∧ AbcColumnLaws Q e o ∧ AbcFirstLaws Q e o ∧ AbcFanLaws Q e o ∧ AbcReturnLaws Q e o ∧ AbcTriLaws Q e o ∧ AbcMirrorLaws Q e o ∧ AbcRayLaws Q e o ∧ AbcLayerLaws Q e o ∧ AbcLateLaws Q e o ∧ AbcQuietLaws Q e o ∧
  AbcGroupingLaws Q e o ∧ AbcGroupEstimates Q e o ∧ AbcDigitLaws Q e o ∧ AbcPatternLaws Q e o ∧ AbcCensusLaws Q e o ∧
  (∃ d, IntrinsicSum Q e e d ∧ AbcPoint Q e o e e d d d ∧ AbcCap Q e o d d) ∧
  (∀ k, rc_count Q e o k → ∃ b c n r z, AbcPoint Q e o e b c n r ∧
    am_mul Q e o k r z ∧ Smaller Q e o z c) ∧
  (AbcUniform Q e o ↔ AbcTail Q e o) ∧ (AbcTail Q e o ↔ AbcRepeatTail Q e o)

theorem abc_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      AbcResult Q e o ∧ hs_member K L (AbcResult Q e o) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have result : AbcResult Q e o :=
    ⟨abc_radical_laws w,abc_support_laws w,abc_point_laws w,abc_gap_laws w,
      abc_motion_laws w,abc_second_laws w,abc_right_laws w,
      abc_norm_laws w,abc_face_laws w,abc_distinct_laws w,abc_chain_laws w,
      abc_fresh_laws w,abc_mass_laws w,abc_moment_laws w,abc_slope_laws w,abc_output_laws w,
      abc_slice_laws w,abc_raised_laws w,abc_spacing_laws w,abc_occurrence_laws w,abc_occurrence_range w,abc_smooth_laws w,abc_parcel_laws w,abc_lift_laws w,abc_fold_laws w,abc_direct_laws w,abc_window_laws w,abc_band_laws w,abc_common_laws w,abc_column_laws w,abc_first_laws w,abc_fan_laws w,abc_return_laws w,abc_tri_laws w,abc_mirror_laws w,abc_ray_laws w,abc_layer_laws w,abc_late_laws w,abc_quiet_laws w,abc_grouping_laws w,
      abc_group_estimates w,abc_digit_laws w,abc_pattern_laws w,abc_census_laws w,abc_small_example w,
      fun _ => abc_linear_fails w,abc_tail_iff w,abc_repeat_tail_iff w⟩
  exact ⟨o,_,_,ra_origin w,sol,result,(hs_member_rule sol _).mp result⟩

#print axioms AbcResult
#print axioms abc_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
