import ParticleProductLabels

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

/-- In a perpendicular blank pair, each factor must vanish on one
    direction. The other direction then determines its label line. -/
theorem particle_product_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (blank : ∀ x, H' x o ↔ F' x o ∨ G' x o) :
    FrameZeros Q e o H' ↔ PairResolution Q e o F' G' := by
  have test := particle_product_pair w kc lp uu vv first second
  constructor
  · rintro ⟨i,j,frame,hi,hj⟩
    have common : ∀ x, ap_value Q e o x x e → ap_value Q e o i x o →
        ap_value Q e o j x o → False := by
      intro x xx ix jx
      have xo := frame_separates w frame (ap_swap w ix am_star_zero) (ap_zero w i)
        (ap_swap w jx am_star_zero) (ap_zero w j)
      exact am_one_live w ((ah_anisotropic w xx).mpr xo)
    have cross : ∀ x y, PlaneFrame Q e o e x y → ap_value Q e o x u o →
        ap_value Q e o y v o → ap_value Q e o u v o := by
      intro x y basis xu yv
      obtain ⟨a,_,yu⟩ := frame_phase w basis ⟨am_one_live w,basis.2.1,uu,xu⟩
      exact ap_linear w yv yu (am_zero_right w (ad_axis w yu))
    apply test.mpr
    rcases (blank i).mp hi with fi|gi
    · rcases (blank j).mp hj with fj|gj
      · exact (common u uu ((first i o).mp fi) ((first j o).mp fj)).elim
      exact cross i j frame ((first i o).mp fi) ((second j o).mp gj)
    rcases (blank j).mp hj with fj|gj
    · exact cross j i ⟨frame.1,frame.2.2.1,frame.2.1,ap_swap w frame.2.2.2 am_star_zero⟩
        ((first j o).mp fj) ((second i o).mp gi)
    exact (common v vv ((second i o).mp gi) ((second j o).mp gj)).elim
  intro pair
  have uv := test.mp pair
  exact ⟨u,v,⟨am_one_live w,uu,vv,uv⟩,(blank u).mpr (.inr ((second u o).mpr uv)),
    (blank v).mpr (.inl ((first v o).mpr (ap_swap w uv am_star_zero)))⟩

#print axioms particle_product_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
