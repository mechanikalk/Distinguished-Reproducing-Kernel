import ThermalCompositionTotals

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

/-- The report built from two constants is total at all measured
    pairs, including the identity. -/
theorem thermal_report_cover (w : rw_marked Q e o f M D P) (a b Y B : X) :
    ChannelCoverage Q e o K L a b (TotalReport Q e o Y B) := by
  intro R S meas
  obtain ⟨ar,as'⟩ := thermal_channel_axis w meas
  obtain ⟨_,F,⟨r,s,I,ry,sb,sf,_,ri⟩,_⟩ := thermal_step_loss w ar as' Y B
  exact ⟨I,F,⟨r,ry,ri⟩,s,sb,sf⟩

/-- Any reporting of the same losses respects the two compositions. -/
theorem thermal_report_composes (w : rw_marked Q e o f M D P)
    {T : X → X → X → X → Prop}
    (rep : ReportsFrom Q e o K L a b Y B T) :
    ChannelComposition Q e o K L a b T := by
  intro R S r s t u first second both rr ss I F i g J h one two prod
  obtain ⟨ri,sf⟩ := rep R S first I F one
  obtain ⟨ri',sg⟩ := rep r s second i g two
  obtain ⟨tj,uh⟩ := rep t u both J h prod
  obtain ⟨j,rj,ij⟩ := thermal_channel_compose w rr ri ri' tj
  obtain ⟨k,sk,fk⟩ := thermal_channel_compose w ss sf sg uh
  exact ⟨j,k,rj,sk,ij,fk⟩

/-- Replacing the output names preserves the upper interval test. -/
theorem thermal_report_window (w : rw_marked Q e o f M D P)
    {T : X → X → X → X → Prop}
    (rep : ReportsFrom Q e o K L a b Y B T)
    (cover : ChannelCoverage Q e o K L a b T) :
    ChannelWindow Q e o K L a b G W T ↔ UpperTest Q e o K L a b G W Y B := by
  constructor
  · intro win x y q R S V H t E C J v U N A F m nx step row ve raw loss vu
    have meas : MeasuredChannels Q e o K L a b R S := ⟨x,y,q,V,step⟩
    obtain ⟨I,f',hit⟩ := cover R S meas
    obtain ⟨⟨r,ry,ri⟩,⟨s,sb,sf⟩⟩ := rep R S meas I f' hit
    obtain ⟨a',fa⟩ := (an_group w).reversible.onto f' I
    obtain ⟨ar,as'⟩ := thermal_channel_axis w meas
    obtain ⟨_,_,_,only⟩ := thermal_step_loss w ar as' Y B
    have eq := am_trans (only _ _ ⟨r,s,I,ry,sb,sf,an_swap w fa,ri⟩).1
      (am_rev (only _ _ loss).1)
    obtain ⟨ma,au⟩ := win x y q R S V H t E C J v U N a' f' I m nx step row ve raw hit
      (an_swap w fa) vu
    exact ⟨thermal_le_trans w ma (thermal_le_same w eq),
      thermal_le_trans w (thermal_le_same w (am_rev eq)) au⟩
  intro test x y q R S V H t E C J v U N A F I m nx step row ve raw hit af vu
  obtain ⟨⟨r,ry,ri⟩,⟨s,sb,sf⟩⟩ := rep R S ⟨x,y,q,V,step⟩ I F hit
  exact test x y q R S V H t E C J v U N A F m nx step row ve raw
    ⟨r,s,I,ry,sb,sf,af,ri⟩ vu

/-- Substitution in the two totals uses equality of comparison rows. -/
theorem thermal_report_move (w : rw_marked Q e o f M D P)
    {T : X → X → X → X → Prop}
    (rep : ReportsFrom Q e o K L a b Y B T)
    (yz : SameRow Q Y Z) (bu : SameRow Q B U) : ReportsFrom Q e o K L a b Z U T := by
  intro R S meas I F hit
  obtain ⟨⟨r,ry,ri⟩,⟨s,sb,sf⟩⟩ := rep R S meas I F hit
  exact ⟨⟨r,am_move w ry am_refl yz am_refl,(ag_rows w am_refl am_refl yz).mp ri⟩,
    s,am_move w sb am_refl bu am_refl,(ag_rows w am_refl am_refl bu).mp sf⟩

#print axioms thermal_report_cover
#print axioms thermal_report_composes
#print axioms thermal_report_window
#print axioms thermal_report_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
