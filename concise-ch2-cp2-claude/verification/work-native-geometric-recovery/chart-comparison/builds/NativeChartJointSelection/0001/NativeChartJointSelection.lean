import NativeChartSelectionEquivalence
import NativeJointSelection

/-! The original typed search on either sign forces the same ordered pair
on both signs. The two admissions can use sign-specific state spaces. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace Concise.NativeChartComparison
variable {m : Nat}

theorem original_joint_iff (u v : ChartAdmission.Coordinate m) :
    (∀ face, OriginalSelected face u v) ↔ NativeSelection.Joint (liftVec u) (liftVec v) :=
  ⟨fun h face => (selected_lift_iff face u v).mpr (h face),
   fun h face => (selected_lift_iff face u v).mp (h face)⟩

theorem original_selected_other {face : Bool} {u v : ChartAdmission.Coordinate m}
    (h : OriginalSelected face u v) (other : Bool) : OriginalSelected other u v :=
  (selected_lift_iff other u v).mp
    (NativeSelection.selected_other ((selected_lift_iff face u v).mpr h) other)

theorem original_joint_iff_two (m : Nat) :
    (∃ u v : ChartAdmission.Coordinate m, ∀ face, OriginalSelected face u v) ↔ m=2 := by
  rw [← NativeSelection.joint_iff_two m]
  constructor
  · rintro ⟨u,v,h⟩
    exact ⟨liftVec u,liftVec v,(original_joint_iff u v).mp h⟩
  · rintro ⟨u,v,h⟩
    exact ⟨readVec u,readVec v,fun f => (selected_readout_iff f u v).mp (h f)⟩

theorem original_phase_range (d : NativeCauchyScalars.CompletedScalar) :
    (∃ u v : ChartAdmission.Coordinate 2, (∀ face, OriginalSelected face u v) ∧
      NativeSelection.phase (liftVec u) (liftVec v)=d) ↔ NativeCompletedPointGeometry.PhaseUnit d := by
  rw [← NativeSelection.phase_range d]
  constructor
  · rintro ⟨u,v,h,he⟩
    exact ⟨liftVec u,liftVec v,(original_joint_iff u v).mp h,he⟩
  · rintro ⟨u,v,h,he⟩
    exact ⟨readVec u,readVec v,fun f => (selected_readout_iff f u v).mp (h f),
      by rw [lift_read,lift_read,he]⟩

end Concise.NativeChartComparison
