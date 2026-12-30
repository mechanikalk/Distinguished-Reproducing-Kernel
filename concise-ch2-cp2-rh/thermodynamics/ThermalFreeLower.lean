import ThermalReportsIff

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

/-- Forget the lower reading without changing the upper one.
    Both zero and the unit can then be reported as the lower loss
    at a single measured step. Composition forbids this. -/
theorem thermal_free_lower (w : rw_marked Q e o f M D P)
    (test : UpperTest Q e o K L a b G W Z U)
    (unique : ∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T →
                (ChannelComposition Q e o K L a b T ∧ ChannelWindow Q e o K L a b G W T ↔
                  ReportsFrom Q e o K L a b Z U T))
    (live : MeasuredChannels Q e o K L a b R S) :
    ∃ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T ∧
      ChannelWindow Q e o K L a b G W T ∧ ¬ ChannelComposition Q e o K L a b T := by
  let T := fun (r s i g : X) => ∃ A F,
    StepLoss Q e o r s Z U A F ∧ IntrinsicSum Q A g i
  have add := (an_group w).reversible.toProbeSum.total
  have free : ∀ r s, MeasuredChannels Q e o K L a b r s → ∀ g, ∃ i, T r s i g := by
    intro r s meas g
    obtain ⟨ar,as'⟩ := thermal_channel_axis w meas
    obtain ⟨A,F,loss,_⟩ := thermal_step_loss w ar as' Z U
    obtain ⟨i,ai⟩ := add A g
    exact ⟨i,A,F,loss,ai⟩
  have cover : ChannelCoverage Q e o K L a b T := by
    intro r s meas
    obtain ⟨i,hit⟩ := free r s meas o
    exact ⟨i,o,hit⟩
  have win : ChannelWindow Q e o K L a b G W T := by
    intro x y q r s V H t E C J v g N A F I m nx step row ve raw hit af vg
    obtain ⟨A',F',loss,af'⟩ := hit
    have eq := (an_group w).cancel (an_swap w af') (an_swap w af) am_refl
    obtain ⟨u,l,i,ru,sl,lf,ai,ui⟩ := loss
    exact test x y q r s V H t E C J v g N A F' m nx step row ve raw
      ⟨u,l,i,ru,sl,lf,(ag_rows w eq am_refl am_refl).mp ai,ui⟩ vg
  refine ⟨T,cover,win,?_⟩
  intro law
  have rep := (unique T cover).mp ⟨law,win⟩
  obtain ⟨i,zero⟩ := free R S live o
  obtain ⟨j,one⟩ := free R S live e
  obtain ⟨p,sp,po⟩ := (rep R S live i o zero).2
  obtain ⟨q,sq,qe⟩ := (rep R S live j e one).2
  exact am_one_live w ((an_group w).cancel qe
    ((ag_rows w (am_congr w sp sq am_refl am_refl) am_refl am_refl).mp po) am_refl)

#print axioms thermal_free_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
