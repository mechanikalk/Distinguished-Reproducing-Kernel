import ParticleRephaseReturn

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

/-- A product represented by any quadratic has equal cross
    readings in the two probe orders. No phase is used here. -/
theorem particle_mean_cross (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (pd : PowerSpace Q e o K r D')
    (compose : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f D' x p)
    (eu : AreaOutput Q e o f H' e u) (fv : AreaOutput Q e o f H' f v)
    (ep : AreaOutput Q e o f I' e p) (fq : AreaOutput Q e o f I' f q)
    (pv : wa Q e f o p v d) : wa Q e f o q u d := by
  obtain ⟨_,px,_⟩ := particle_area_total w kc two three ph p
  obtain ⟨_,qy,_⟩ := particle_area_total w kc two three ph q
  obtain ⟨_,di,_⟩ := (an_group w).inverse d
  have xf := particle_closure_polar w kc two three ph fv px (wa_flip w pv di)
  have ye := particle_closure_polar w kc two three pd (compose _ _ _ ep px) (compose _ _ _ fq qy) xf
  exact wa_flip w (particle_closure_polar w kc two three ph qy eu ye) (an_swap w di)

/-- If two column gains sum to minus one, the cross equality
    forces the original area to vanish. -/
theorem particle_mean_collapse (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (mu : am_mul Q e o m u p) (nv : am_mul Q e o n v q)
    (cross : ∀ d, wa Q e f o p v d → wa Q e f o q u d) : wa Q e f o u v o := by
  obtain ⟨d,uv⟩ := wa_total w u v
  obtain ⟨b,db,_⟩ := (an_group w).inverse d
  obtain ⟨x,md,_⟩ := am_total w (ad_axis w mu) d
  obtain ⟨y,nb,_⟩ := am_total w (ad_axis w nv) b
  obtain ⟨z,nd,_⟩ := am_total w (ad_axis w nv) d
  have yx := wa_unique w (wa_scale w (wa_flip w uv db) nv nb) (cross x (wa_scale w uv mu md))
  have zx := ag_distrib w db nd (am_move w nb am_refl am_refl yx) (am_zero_right w (ad_axis w nv))
  obtain ⟨l,gd,_⟩ := am_total w (ad_axis w (sign_unit w neg)) d
  have lo := (an_group w).single (ad_right w (an_group w) mn md nd gd) (an_swap w zx)
  have ng : ¬ SameRow Q g o := fun go =>
    am_one_live w ((am_zero w (sign_unit w neg)).mpr (.inl go))
  exact wa_compat w uv am_refl am_refl (((am_zero w gd).mp lo).resolve_left ng)

#print axioms particle_mean_cross
#print axioms particle_mean_collapse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
