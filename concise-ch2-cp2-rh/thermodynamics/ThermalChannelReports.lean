import ThermalUpperSelection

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

/-- The two multipliers really occur together on a measured step. -/
def MeasuredChannels (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b R S : X) : Prop :=
  ∃ x y q V, WeightedStep Q e o K L a b x y q R S V

/-- A relation may give many names at a measured pair. Require
    existence, with no prior uniqueness, ordering or scalar formula. -/
def ChannelCoverage (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b : X) (T : X → X → X → X → Prop) : Prop :=
  ∀ R S, MeasuredChannels Q e o K L a b R S → ∃ I F, T R S I F

/-- Compose the sum I of the two losses with multiplier R and
    the lower loss F with S. Quantify over every measured product. -/
def ChannelComposition (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b : X) (T : X → X → X → X → Prop) : Prop :=
  ∀ R S r s t u, MeasuredChannels Q e o K L a b R S →
    MeasuredChannels Q e o K L a b r s → MeasuredChannels Q e o K L a b t u →
    am_mul Q e o R r t → am_mul Q e o S s u →
    ∀ I F i g J h, T R S I F → T r s i g → T t u J h →
      ∃ j k, am_mul Q e o R i j ∧ am_mul Q e o S g k ∧
        IntrinsicSum Q I j J ∧ IntrinsicSum Q F k h

/-- Test only the upper difference A, obtained by solving A+F=I.
    Both endpoints of the interval are allowed. -/
def ChannelWindow (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b G W : X) (T : X → X → X → X → Prop) : Prop :=
  ∀ x y q R S V H t E C J v U N A F I m,
    ¬ SameRow Q x o → WeightedStep Q e o K L a b x y q R S V →
    ShellRow Q e o K L y H t E C J → am_mul Q e o v E R →
    StepLoss Q e o E C G W U N → T R S I F → IntrinsicSum Q A F I →
    am_mul Q e o v U m → RadialLe Q e o m A ∧ RadialLe Q e o A U

/-- A one-channel loss with total Y. -/
def ChannelLoss (Q : X → X → Prop) (e o R Y I : X) : Prop :=
  ∃ r, am_mul Q e o R Y r ∧ IntrinsicSum Q r I Y

/-- The report supplied by two totals. This is a candidate, with
    no order or interval test in its definition. -/
def TotalReport (Q : X → X → Prop) (e o Y B R S I F : X) : Prop :=
  ChannelLoss Q e o R Y I ∧ ChannelLoss Q e o S B F

/-- An arbitrary report may use any representatives of the same rows. -/
def ReportsFrom (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b Y B : X) (T : X → X → X → X → Prop) : Prop :=
  ∀ R S, MeasuredChannels Q e o K L a b R S →
    ∀ I F, T R S I F → TotalReport Q e o Y B R S I F

#print axioms MeasuredChannels
#print axioms ChannelCoverage
#print axioms ChannelComposition
#print axioms ChannelWindow
#print axioms ChannelLoss
#print axioms TotalReport
#print axioms ReportsFrom
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
