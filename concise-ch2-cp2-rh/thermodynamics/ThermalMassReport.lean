import ThermalMassSup
import ThermalResponse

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

/-- Match the unique mode solution with the total chosen by
    composition and the window on the same measured intervals. -/
theorem thermal_mass_report (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a) :
    ∃ Y B Z G W, ModeReading Q e o K L a b Y B Z ∧
      (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
        am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
      ro_positive Q e o Y ∧ ro_positive Q e o B ∧ ro_positive Q e o Z ∧
      IntrinsicSum Q Z B Y ∧
      ChannelCoverage Q e o K L a b (TotalReport Q e o Y B) ∧
      ChannelComposition Q e o K L a b (TotalReport Q e o Y B) ∧
      ChannelWindow Q e o K L a b G W (TotalReport Q e o Y B) ∧
      (∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T →
        ChannelComposition Q e o K L a b T → ChannelWindow Q e o K L a b G W T →
        ReportsFrom Q e o K L a b Y B T) ∧
      ∀ t, (∀ v, EmittedLoss Q e o K L a b (TotalReport Q e o Y B) v →
        RadialLe Q e o v t) ↔ RadialLe Q e o Z t := by
  obtain ⟨Y,B,Z,G,W,read,raw,py,pb,_,_,_,cover,law,win,unique,_⟩ :=
    thermal_report_family w k' l' ca cb nb bd low
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,only,_,_,pz,_,zb,_⟩ :=
    thermal_response w k' l' two three ca cb nb bd low
  obtain ⟨y,t,z⟩ := (only _ _ _).mp read
  have pZ := ro_pos_transfer w pz (am_rev z)
  have zy := (ag_rows w z t y).mpr zb
  have sup := thermal_emitted_cut w k' l' ca cb nb bd low py pb pZ zy cover
    ((unique _ cover).mp ⟨law,win⟩)
  exact ⟨Y,B,Z,G,W,read,raw,py,pb,pZ,zy,cover,law,win,
    fun _ cov comp window => (unique _ cov).mp ⟨comp,window⟩,sup.2.2⟩

#print axioms thermal_mass_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
