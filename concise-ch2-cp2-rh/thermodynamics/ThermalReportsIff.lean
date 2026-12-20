import ThermalReportWindow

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

/-- Composition reduces the reports to two unknown totals.
    The single upper comparison fixes both. Conversely, all names
    for the measured losses give the same comparisons. -/
theorem thermal_reports_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bb : IntrinsicSum Q b b n) (low : ro_less Q e o n a)
    (test : UpperTest Q e o K L a b G W Z U)
    (only : ∀ Y B, UpperTest Q e o K L a b G W Y B ↔ SameRow Q Y Z ∧ SameRow Q B U) :
    ∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T →
      (ChannelComposition Q e o K L a b T ∧ ChannelWindow Q e o K L a b G W T ↔
        ReportsFrom Q e o K L a b Z U T) := by
  intro T cover
  constructor
  · rintro ⟨law,win⟩
    obtain ⟨Y,B,rep⟩ := thermal_composition_totals w k' l' ca cb nb bb low cover law
    obtain ⟨yz,bu⟩ := (only Y B).mp ((thermal_report_window w rep cover).mp win)
    exact thermal_report_move w rep yz bu
  intro rep
  exact ⟨thermal_report_composes w rep,(thermal_report_window w rep cover).mpr test⟩

/-- Composition alone admits the zero assignment. The measured upper
    comparison rules it out at the very same counts and raw weight. -/
theorem thermal_zero_report (w : rw_marked Q e o f M D P)
    (pz : ro_positive Q e o Z)
    (only : ∀ Y B, UpperTest Q e o K L a b G W Y B ↔ SameRow Q Y Z ∧ SameRow Q B U) :
    ChannelCoverage Q e o K L a b (TotalReport Q e o o o) ∧
    ChannelComposition Q e o K L a b (TotalReport Q e o o o) ∧
    ¬ ChannelWindow Q e o K L a b G W (TotalReport Q e o o o) := by
  have rep : ReportsFrom Q e o K L a b o o (TotalReport Q e o o o) :=
    fun _ _ _ _ _ hit => hit
  have cover := thermal_report_cover (K := K) (L := L) w a b o o
  refine ⟨cover,thermal_report_composes w rep,?_⟩
  intro win
  have oz := ((only o o).mp ((thermal_report_window w rep cover).mp win)).1
  exact pz.2 (am_rev oz)

#print axioms thermal_reports_iff
#print axioms thermal_zero_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
