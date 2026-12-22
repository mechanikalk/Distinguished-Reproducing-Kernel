import ParticleMeanAction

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

/-- The representing quadratic for the product acquires two
    factors when its two inputs acquire one each. -/
theorem particle_mean_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (rd : Aligned Q e d)
    (closed : (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p)) :
    (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' (SectionScale Q e o d H') ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f D' x p) := by
  obtain ⟨I',pi,ih,D',pd,rule⟩ := closed
  have scale := (particle_power_space w kc lp r).2.1.1
  refine ⟨_,scale d _ rd pi,section_scale (R:=R') (F:=I') (G:=H') (a:=d) ih,
    _,scale d _ rd (scale d _ rd pd),?_⟩
  intro x v q xv vq
  obtain ⟨u,xu,_⟩ := particle_area_total w kc two three pi x
  obtain ⟨p,up,_⟩ := particle_area_total w kc two three ph u
  obtain ⟨_,dp,dl⟩ := particle_closure_twice w kc lp two three ph pi rd xu up xv vq
  exact particle_closure_scale w (particle_closure_scale w (rule x u p xu up) dp) dl

/-- If a scaled product gives the scaled third member, its
    unscaled product is represented by an actual quadratic too. -/
theorem particle_mean_descend (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) {H' I' J' R' : X → X → Prop} {s : X} :
    let valid := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    cycle H' I' J' → Aligned Q e s →
    read (scale s H') (scale s I') (scale s J') → valid H' := by
  intro valid cycle read scale
  rintro ⟨ph,pi,pj,ih,_⟩ rs ⟨act,rule⟩
  have live := particle_mean_nonzero w kc lp two three ph rs act
  obtain ⟨v,rv,_,_,_,vs,_⟩ := am_inverse w rs live
  have rescale := (particle_power_space w kc lp r).2.1.1
  refine ⟨ph,⟨I',pi,ih,_,rescale v _ rv (rescale v _ rv (rescale s _ rs pj)),?_⟩,s,rs,act⟩
  intro x u p xu up
  obtain ⟨y,xy,_⟩ := particle_area_total w kc two three (rescale s _ rs pi) x
  obtain ⟨q,yq,_⟩ := particle_area_total w kc two three (rescale s _ rs ph) y
  obtain ⟨_,sp,sl⟩ := particle_closure_twice w kc lp two three ph pi rs xu up xy yq
  exact particle_closure_scale w (particle_closure_scale w (rule x y q xy yq)
    (particle_reassociate w vs sl am_one_left)) (particle_reassociate w vs sp am_one_left)

#print axioms particle_mean_product
#print axioms particle_mean_descend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
