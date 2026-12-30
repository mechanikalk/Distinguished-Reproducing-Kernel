import ParticleProductRoot
import ParticleProductUnit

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

/-- Every quadratic vanishes somewhere on the unit shell. A blank
    highest coefficient is the omitted direction of the chart.
    Otherwise the recovered scalar square root supplies a finite slope.
    Homogeneity takes the resulting blank reading to unit norm. -/
theorem particle_product_zero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') :
    ∃ u, ap_value Q e o u u e ∧ H' u o := by
  obtain ⟨a,b,c,ra,rb,rc,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  rcases ro_cases w c with co|nc
  · have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    have north : BlockTwo Q e o f f o o e o :=
      ⟨o,e,o,o,o,e,⟨am_null w,am_unit,f,am_one_left,(zero f).1⟩,
        ⟨am_zero_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left⟩,am_refl⟩
    obtain ⟨y,hy,cy⟩ := fit f o o e o north
    have sc : Blend Q e o o o e o a b c o c :=
      ⟨o,o,c,o,c,o,am_zero_left,am_zero_left,am_one_left,am_zero_left,(zero c).1,(zero o).1,(zero c).2⟩
    exact ⟨f,(particle_primitive_basis w).2.2.1,particle_section_rows w kc ph.1 hy
      (am_trans (particle_blend_same w cy sc) co)⟩
  obtain ⟨s,rs,root⟩ := particle_product_root w two ra rb rc nc
  obtain ⟨x,point⟩ := particle_frame_make w am_unit rs
  obtain ⟨z,hx,read⟩ := (particle_block_chart w (d:=o)).2.1 fit s x point
  have blank := particle_section_rows w kc ph.1 hx (particle_ray_same w read root)
  obtain ⟨_,_,_,sy,sum⟩ := point
  have xe := (ap_coordinates w sum sy am_unit).1
  have nx : ¬ SameRow Q x o := fun xo =>
    am_one_live w (ap_unique w (ap_compat w xe xo am_refl am_refl) (ap_zero w e))
  obtain ⟨u,d,uu,dx⟩ := particle_product_unit_label w nx
  obtain ⟨_,_,_,scale,hu⟩ := ph.2 d x u o dx blank
  exact ⟨u,uu,particle_section_rows w kc ph.1 hu ((am_zero w scale).mpr (.inr am_refl))⟩

#print axioms particle_product_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
