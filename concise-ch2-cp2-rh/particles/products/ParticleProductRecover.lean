import ParticleProductSame
import ParticleProductClass
import ParticleProductMake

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

/-- Factorization is a conclusion. Any live quadratic with a blank
    frame must be a single multiple of the product of a pair which
    recovers the entire comparison. -/
theorem particle_product_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ph : PowerSpace Q e o K r H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    FrameZeros Q e o H' ↔ ∃ F' G' T' a, PairResolution Q e o F' G' ∧ PowerSpace Q e o K r T' ∧
        SectionProduct Q e o F' G' T' ∧ ¬ SameRow Q a o ∧ SectionRatio Q e o T' H' a := by
  constructor
  · rintro ⟨u,v,frame,hu,hv⟩
    let F' := fun x a => ap_value Q e o x u a
    let G' := fun x a => ap_value Q e o x v a
    have first : ∀ x a, F' x a ↔ ap_value Q e o x u a := fun _ _ => Iff.rfl
    have second : ∀ x a, G' x a ↔ ap_value Q e o x v a := fun _ _ => Iff.rfl
    have pair := (particle_resolution_labels w kc lp).mpr ⟨u,v,frame,first,second⟩
    have pf := (particle_primitive_label w kc two three).mpr ⟨u,first⟩
    have pg := (particle_primitive_label w kc two three).mpr ⟨v,second⟩
    obtain ⟨T',pt,prod⟩ := particle_product_make w kc two three pf pg
    have blank := particle_orbit_product_zero w kc two three pf.1 pg.1 pt.1 prod
    have tu := (blank u).mpr (.inr ((second u o).mpr frame.2.2.2))
    have tv := (blank v).mpr (.inl ((first v o).mpr (ap_swap w frame.2.2.2 am_star_zero)))
    have lt := (particle_product_class w kc lp two three four frame.2.1 frame.2.2.1
      first second pt prod).1
    obtain ⟨a,ratio,_⟩ := particle_product_same w kc lp two three four frame pt lt tu tv ph hu hv
    obtain ⟨x,z,hx,nz⟩ := live
    obtain ⟨b,tx⟩ := (particle_span w kc two three pt.1 x).1
    exact ⟨F',G',T',a,pair,pt,prod,fun ao => nz ((am_zero w (ratio x b z tx hx)).mpr (.inl ao)),ratio⟩
  rintro ⟨F',G',T',a,pair,pt,prod,_,ratio⟩
  obtain ⟨u,v,frame,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  have tests := particle_product_class w kc lp two three four frame.2.1 frame.2.2.1 first second pt prod
  have th := particle_orbit_ratio w kc lp two three pt.1 ph.1 live ratio
  exact (particle_orbit_zeros w kc lp two three pt.1 ph.1 th).mp (tests.2.2.1.mpr pair)

#print axioms particle_product_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
