import ParticleCovarianceReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Rescaling commutes with the two-image sum, even for zero scale. -/
theorem particle_probe_scale (w : rw_marked Q e o f M D₀ P)
    (tr : TraceGain Q e o R' S' A' g) :
    TraceGain Q e o R' S' (SectionScale Q e o d A') g := by
  rintro x y z u v h p xy xz ⟨a,xa,da⟩ ⟨b,yb,db⟩ ⟨c,zc,dc⟩ vh
  obtain ⟨s,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  have gp := tr x y z a b c s xy xz xa yb zc bc
  exact particle_trace_commute w gp da (particle_merge w bc db dc vh)

/-- The common unit reading detects the zero multiplier. -/
theorem particle_probe_zero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pa : PowerSpace Q e o K r A') (ax : A' x e) (rd : Aligned Q e d) :
    (∀ x, SectionScale Q e o d A' x o) ↔ SameRow Q d o := by
  constructor
  · intro zero
    obtain ⟨a,xa,da⟩ := zero x
    exact am_congr w (am_one_right w rd) da am_refl
      (particle_section_single w kc two three pa.1 ax xa)
  intro blank y
  obtain ⟨a,ya⟩ := (particle_span w kc two three pa.1 y).1
  exact ⟨a,ya,am_move w am_zero_left (am_rev blank) am_refl am_refl⟩

/-- A trace gain gives a census witness at the intrinsic count,
    including for blank slices. -/
theorem particle_probe_count (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (tq : am_mul Q e o t q u)
    (tr : TraceGain Q e o R' S' H' u) :
    CensusGain Q e o K R' S' H' q := by
  have cr := rc_succ (count_one w) two
  obtain ⟨v,tt,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ cr three))) t
  exact ⟨r,t,v,u,⟨ph,tr⟩,(thermal_census_shape w cr (an_swap w three) tt).mpr
    ⟨am_refl,am_refl⟩,tq⟩

#print axioms particle_probe_scale
#print axioms particle_probe_zero
#print axioms particle_probe_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
