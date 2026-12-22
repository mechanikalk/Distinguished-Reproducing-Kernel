import ParticleSquareDiagonal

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

/-- For every reversal there is a centered section giving the
    correct unit diagonal with its partner but admitting no completion.
    It is the square of the unit evaluation. -/
theorem particle_square_outside (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e) :
    ∃ F' G', PowerSpace Q e o K r F' ∧ F' e e ∧ F' o o ∧
        SectionSpan Q e o (fun _ => True) K G' ∧ PartnerRead Q e o R' F' G' ∧ G' e o ∧
        (¬ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ∧
        ¬ ∃ A', PairResolution Q e o F' A' := by
  let A' := fun x z => ap_value Q e o x e z
  have pa := (particle_primitive_label w kc two three (F':=A')).mpr ⟨e,fun _ _ => Iff.rfl⟩
  obtain ⟨F',pf,mul⟩ := particle_product_make w kc two three pa pa
  have read : ∀ x a b, A' x a → am_mul Q e o a a b → F' x b := by
    intro x a b ax aa
    obtain ⟨z,fz⟩ := (particle_span w kc two three pf.1 x).1
    exact particle_section_rows w kc pf.1 fz (am_congr w (mul x a a z ax ax fz) aa am_refl am_refl)
  have fe := read e e e (ap_scalar w am_unit) am_one_left
  have fo := read o o o (ap_zero w e) am_zero_left
  obtain ⟨G',sg,fg⟩ := particle_partner_span w kc lp rev pf.1
  obtain ⟨x,y,xy,ye⟩ := particle_partner_onto w kc lp rev cells e
  have xe := ap_compat w ((particle_unit_cells w kc lp).mp (cells x y xy)) am_refl ye am_refl
  obtain ⟨z,gz⟩ := (particle_span w kc two three sg y).1
  have zo := am_star_congr w (fg x y o z xy (read x o o xe am_zero_left) gz) am_star_zero am_refl
  have ge := particle_partner_input w kc sg (particle_section_rows w kc sg gz zo) ye
  have no : ¬ PowerSpace Q e o K e F' := by
    intro ph
    have re := particle_order_separate w kc two three pf ph fe (am_one_live w)
    exact am_one_live w ((an_group w).cancel two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2 re)
  refine ⟨F',G',pf,fe,fo,sg,fg,ge,fun sq => no ((particle_square_exact w kc two three pf.1).mp ⟨fo,sq⟩),?_⟩
  rintro ⟨A',pair⟩
  obtain ⟨⟨u,_,label⟩,_⟩ := (particle_partner_resolution w kc lp).mp pair
  exact no ((particle_primitive_label w kc two three).mpr ⟨u,label⟩)

#print axioms particle_square_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
