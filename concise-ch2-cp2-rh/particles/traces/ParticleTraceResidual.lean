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

/-- Subtract the twice-weighted part of a triple trace.
    The same diagonal contribution occurs on both sides, leaving
    the opposite multiplier on the remaining reading. -/
theorem particle_trace_residual (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ds : IntrinsicSum Q d s o) (twice : IntrinsicSum Q d d k)
    (fa : am_mul Q e o d x u) (sum : IntrinsicSum Q u v y)
    (ty : am_mul Q e o t z y) (da : am_mul Q e o d a z) (ka : am_mul Q e o k a l)
    (ap : IntrinsicSum Q a b x) (aq : IntrinsicSum Q l m v) :
    am_mul Q e o s b m := by
  have law := an_group w
  have zz := ad_right w law twice da da ka
  have ly := ad_right w law three ((ri_double w two).mpr zz) am_one_left ty
  obtain ⟨p,db,_⟩ := am_total w (ad_axis w fa) b
  obtain ⟨q,sb,_⟩ := am_total w (az_diff_axis w (ad_axis w fa) (am_null w) ds) b
  obtain ⟨n,pm⟩ := law.reversible.toProbeSum.total p m
  have yn := raq_medial w (ag_distrib w ap da db fa) aq (an_swap w ly) pm sum
  have no := law.cancel yn (law.reversible.toProbeSum.zero (ra_origin w) y).2 am_refl
  have po := (ag_rows w am_refl am_refl no).mp pm
  exact am_move w sb am_refl am_refl (an_unique w (ad_right w law ds db sb am_zero_left) po)

#print axioms particle_trace_residual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
