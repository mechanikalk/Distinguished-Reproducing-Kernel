import ThermalFreeLower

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

/-- The two requirements hold together on the measured solution.
    Across all covering relations they determine the reports up to
    row names. Each requirement separately admits alternatives. -/
theorem thermal_report_family (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bb : IntrinsicSum Q b b n) (low : ro_less Q e o n a) :
    ∃ Z U N G W, ModeReading Q e o K L a b Z U N ∧
      (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
        am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
      ro_positive Q e o Z ∧ ro_positive Q e o U ∧ UpperTest Q e o K L a b G W Z U ∧
      (∀ Y B, UpperTest Q e o K L a b G W Y B ↔ SameRow Q Y Z ∧ SameRow Q B U) ∧
      (∀ x, ∃ y q R S V, WeightedStep Q e o K L a b x y q R S V) ∧
      ChannelCoverage Q e o K L a b (TotalReport Q e o Z U) ∧
      ChannelComposition Q e o K L a b (TotalReport Q e o Z U) ∧
      ChannelWindow Q e o K L a b G W (TotalReport Q e o Z U) ∧
      (∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T →
        (ChannelComposition Q e o K L a b T ∧ ChannelWindow Q e o K L a b G W T ↔
          ReportsFrom Q e o K L a b Z U T)) ∧
      ChannelCoverage Q e o K L a b (TotalReport Q e o o o) ∧
      ChannelComposition Q e o K L a b (TotalReport Q e o o o) ∧
      ¬ ChannelWindow Q e o K L a b G W (TotalReport Q e o o o) ∧
      ∃ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T ∧
        ChannelWindow Q e o K L a b G W T ∧ ¬ ChannelComposition Q e o K L a b T := by
  obtain ⟨Z,U,N,G,W,read,raw,pz,pu,test,only⟩ :=
    thermal_upper_selection w k' l' ca cb nb bb low
  have make := thermal_step_exists w k' l' ca cb
  have unique := thermal_reports_iff w k' l' ca cb nb bb low test only
  have cover := thermal_report_cover (K := K) (L := L) w a b Z U
  obtain ⟨law,win⟩ := (unique _ cover).mpr (fun _ _ _ _ _ hit => hit)
  obtain ⟨zero,comp,fail⟩ := thermal_zero_report w pz only
  obtain ⟨y,q,R,S,V,step⟩ := make e
  have live : MeasuredChannels Q e o K L a b R S := ⟨e,y,q,V,step⟩
  exact ⟨Z,U,N,G,W,read,raw,pz,pu,test,only,make,cover,law,win,unique,zero,comp,fail,
    thermal_free_lower w test unique live⟩

#print axioms thermal_report_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
