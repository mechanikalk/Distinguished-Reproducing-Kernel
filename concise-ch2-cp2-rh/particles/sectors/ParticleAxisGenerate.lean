import ParticleTransverseRead
import ParticlePowerSpace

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

/-- A live homogeneous member suffices to include every section
    of this order which is constant on the unit slice. The action
    used to isolate the axis does not assume an invariant axis. -/
theorem particle_axis_generate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F') (power : SectionPower Q e o F' j)
    (hit : F' x z) (nz : ¬ SameRow Q z o)
    (target : PowerSpace Q e o K j H') (flat : ∀ s x, FramePoint Q e o f x e s → H' x h) : 𝒮 H' := by
  have sec := space.1 _ mem
  have order : SectionOrder Q e o K j := ⟨F',sec,⟨x,z,hit,nz⟩,power⟩
  have both := particle_space_both space (particle_power_space w kc lp j)
  obtain ⟨G',y,gg,ey,ny⟩ := particle_at_unit w kc lp two three both ⟨mem,sec,power⟩ power hit nz
  obtain ⟨a,b,c,d,ra,_,_,_,chart,_,_⟩ := particle_chart_complete w kc two three four order gg.2.1 gg.2.2
  obtain ⟨v,ev,ray⟩ := chart o e (particle_unit_slice w)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have blank : RayValue Q e o o a b c d a :=
    ⟨o,o,o,a,b,o,am_zero_left,am_zero_left,am_zero_left,(zero a).2,(zero b).2,am_zero_left,(zero a).2⟩
  have ya := am_trans (particle_section_single w kc two three gg.2.1 ey ev) (particle_ray_same w ray blank)
  obtain ⟨u,ru,_,_,_,ua,_⟩ := am_inverse w ra (fun ao => ny (am_trans ya ao))
  obtain ⟨I',ii,fixed⟩ := particle_transverse_read w kc lp both gg chart
  have rh := particle_section_aligned w kc target.1 (flat o e (particle_unit_slice w))
  obtain ⟨p,hu,_⟩ := am_total w rh u
  have pa := am_compose w hu ua (am_one_right w rh)
  have scaled := both.2.1.1 p I' (ad_axis w pa) ii
  have slice : ∀ s x, FramePoint Q e o f x e s → SectionScale Q e o p I' x h :=
    fun s x pt => ⟨a,fixed s x pt,pa⟩
  obtain ⟨_,_,_,_,_,_,_,_,read,_,test⟩ :=
    particle_chart_complete w kc two three four order scaled.2.1 scaled.2.2
  have rows := particle_chart_unique w kc two three scaled.2.1 read (particle_flat_chart w slice)
  exact space.2.2.1 _ _ scaled.1
    ((test H' target.1 target.2 h o o o (particle_flat_chart w flat)).mpr rows)

#print axioms particle_axis_generate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
