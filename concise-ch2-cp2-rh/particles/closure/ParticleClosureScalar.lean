import ParticleClosureRecover
import ParticleClosureSymmetry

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

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Scalar covariance in the input follows by exchanging the two
    arguments in the polarization, then scaling the area. -/
theorem particle_closure_scalar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (xu : AreaOutput Q e o f H' x u)
    (yv : AreaOutput Q e o f H' y v) (dx : am_mul Q e o d x y) :
    am_mul Q e o d u v := by
  have rd := ad_axis w dx
  obtain ⟨l,du,_⟩ := am_total w rd u
  have read : ∀ b, ∃ c, wa Q e f o l b c ∧ wa Q e f o v b c := by
    intro b
    obtain ⟨p,bp,_⟩ := particle_area_total w kc two three ph b
    obtain ⟨a,ub⟩ := wa_total w u b
    obtain ⟨c,da,_⟩ := am_total w rd a
    have px := particle_closure_polar w kc two three ph xu bp ub
    exact ⟨c,wa_scale w ub du da,
      particle_closure_polar w kc two three ph bp yv (area_scale_right w px dx da)⟩
  obtain ⟨_,lf,vf⟩ := read f
  obtain ⟨b,le,ve⟩ := read e
  obtain ⟨_,neg,_⟩ := (an_group w).inverse b
  exact am_move w du am_refl am_refl (frame_separates w (particle_primitive_basis w)
    (wa_read w lf) (wa_read w vf) (wa_other w (wa_flip w le neg)) (wa_other w (wa_flip w ve neg)))

/-- Doubling the number of factors in the product makes the
    common scalar act twice. -/
theorem particle_closure_twice (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (rd : Aligned Q e d)
    (xu : AreaOutput Q e o f I' x u) (up : AreaOutput Q e o f H' u p)
    (xv : AreaOutput Q e o f (SectionScale Q e o d I') x v)
    (vq : AreaOutput Q e o f (SectionScale Q e o d H') v q) :
    ∃ l, am_mul Q e o d p l ∧ am_mul Q e o d l q := by
  have scale := (particle_power_space w kc lp r).2.1.1
  obtain ⟨_,du,_⟩ := am_total w rd u
  have uv := particle_area_unique w kc two three (scale d I' rd pi) (particle_closure_scale w xu du) xv
  obtain ⟨l,vl,_⟩ := particle_area_total w kc two three ph v
  have dp := particle_closure_scalar w kc two three ph up vl (am_move w du am_refl am_refl uv)
  obtain ⟨_,dl,_⟩ := am_total w rd l
  have lq := particle_area_unique w kc two three (scale d H' rd ph) (particle_closure_scale w vl dl) vq
  exact ⟨l,dp,am_move w dl am_refl am_refl lq⟩

#print axioms particle_closure_scalar
#print axioms particle_closure_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
