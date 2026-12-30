import ParticleTraceRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The two signs of one and two have six unequal pairs of rows. -/
theorem particle_trace_distinct (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o) :
    (¬ SameRow Q r g) ∧ (¬ SameRow Q h e) ∧ (¬ SameRow Q r h) ∧
      (¬ SameRow Q r e) ∧ (¬ SameRow Q g h) ∧ (¬ SameRow Q g e) := by
  have rt : ¬ SameRow Q r g := fun rg => roc_live w (rc_succ (count_one w) two) three
    ((an_group w).single ((ag_rows w rg am_refl am_refl).mp three) (an_swap w neg))
  have re : ¬ SameRow Q r e := fun he => am_one_live w
    ((an_group w).cancel two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2 he)
  exact ⟨rt,fun he => rt (an_unique w (an_swap w ((ag_rows w am_refl he am_refl).mp opp)) neg),
    fun rh => ri_two_live w two ((an_fixed w opp).mp rh),re,
    fun gh => re (an_unique w (an_swap w opp) (an_swap w ((ag_rows w am_refl gh am_refl).mp neg))),
    fun ge => an_distinct w neg (am_rev ge)⟩

#print axioms particle_trace_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
