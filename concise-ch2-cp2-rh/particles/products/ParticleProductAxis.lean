import ParticleOrbitReturn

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

/-- The endpoint readings of an arbitrary quadratic are its two
    pure coefficients. If both vanish, only the middle response
    remains. No factorization or prior scalar response is used. -/
theorem particle_product_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ph : PowerSpace Q e o K r H') (he : H' e o) (hf : H' f o) :
    AxisWeight Q e o K L e H' := by
  obtain ⟨a,b,c,_,_,_,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have east : BlockTwo Q e o f e e o o o :=
    ⟨e,o,e,o,o,o,⟨am_unit,am_null w,o,am_zero_left,(zero e).2⟩,
      ⟨am_one_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left⟩,am_refl⟩
  have north : BlockTwo Q e o f f o o e o :=
    ⟨o,e,o,o,o,e,⟨am_null w,am_unit,f,am_one_left,(zero f).1⟩,
      ⟨am_zero_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left⟩,am_refl⟩
  obtain ⟨x,hx,ax⟩ := fit e e o o o east
  obtain ⟨y,hy,cy⟩ := fit f o o e o north
  have sa : Blend Q e o e o o o a b c o a :=
    ⟨a,o,o,o,a,o,am_one_left,am_zero_left,am_zero_left,am_zero_left,(zero a).2,(zero o).1,(zero a).2⟩
  have sc : Blend Q e o o o e o a b c o c :=
    ⟨o,o,c,o,c,o,am_zero_left,am_zero_left,am_one_left,am_zero_left,(zero c).1,(zero o).1,(zero c).2⟩
  have ao := am_trans (particle_blend_same w sa ax) (particle_section_single w kc two three ph.1 hx he)
  have co := am_trans (particle_blend_same w sc cy) (particle_section_single w kc two three ph.1 hy hf)
  have chart := (particle_block_chart w (d:=o)).2.1 fit
  have ord : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  exact (particle_line_support w kc lp two three four ord ph chart one).mpr
    ⟨fun h => (h ao).elim,fun _ => am_refl,fun h => (h co).elim,fun h => (h am_refl).elim⟩

#print axioms particle_product_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
