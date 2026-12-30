import ParticleDiagonalReturn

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

/-- On a ray, the odd parts at opposite inputs cancel. Evenness gives
    the same output for both signs, so it must equal the quadratic term.
    This also applies to the zero scale. -/
theorem particle_factor_even_ray (w : rw_marked Q e o f M D₀ P)
    (even : ∀ x y, IntrinsicSum Q x y o → ∀ z, H' x z ↔ H' y z)
    (law : RayLaw Q e o H' x o b c d) (sx : am_mul Q e o s x y)
    (ss : am_mul Q e o s s u) (hy : H' y z) : am_mul Q e o u c z := by
  obtain ⟨p,sp,_⟩ := (an_group w).inverse s
  obtain ⟨v,px,_⟩ := am_total w (az_diff_axis w (ad_axis w sx) (am_null w) sp) x
  have yv := ad_right w (an_group w) sp sx px am_zero_left
  have hv := (even y v yv z).mp hy
  obtain ⟨_,_,_,_,_,uc,_,_,_,kl,gk,gl⟩ :=
    particle_diagonal_split w sp ss (law s y z sx hy) (law p v z px hv)
  have ko := (an_fixed w kl).mp ((an_group w).cancel gk gl am_refl)
  exact am_move w uc am_refl am_refl ((rc_add_zero w ko).mp gk)

/-- Centering removes the constant. The coefficient detected at the
    unit scale therefore controls every displacement of the same ray. -/
theorem particle_factor_even (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H') (center : H' o o)
    (even : ∀ x y, IntrinsicSum Q x y o → ∀ z, H' x z ↔ H' y z) :
    PowerSpace Q e o K r H' := by
  refine ⟨sh,?_⟩
  intro s x y z sx hx
  obtain ⟨b,c,d,law,_⟩ := particle_diagonal_coeff w kc two three sh center x
  have cz : SameRow Q c z := am_congr w am_one_left
    (particle_factor_even_ray w even law am_one_left am_one_left hx) am_refl am_refl
  obtain ⟨u,ss,_⟩ := am_total w (ad_axis w sx) s
  obtain ⟨v,hy⟩ := (particle_span w kc two three sh y).1
  exact ⟨u,v,rpow_succ (rpow_one w (ad_axis w sx)) two ss,
    am_move w (particle_factor_even_ray w even law sx ss hy) am_refl cz am_refl,hy⟩

#print axioms particle_factor_even_ray
#print axioms particle_factor_even
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
