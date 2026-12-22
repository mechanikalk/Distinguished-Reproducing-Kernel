import ParticleTripodPoint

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

/-- At frame coordinates (1,i) the sum of squares vanishes.
    The pinned reversal has coordinates (i,1) there. Both values
    of the section are i independently of the endpoint readings. -/
theorem particle_tripod_probe (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e) (pin : Z' e f)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o) :
    H' o o ∧ ∃ u v i, Z' u v ∧ H' u i ∧ H' v i ∧ ¬ SameRow Q i o ∧
      ∀ j, am_star Q e o i j → am_mul Q e o g i j := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have block := particle_tripod_block w (ap_zero w e) (ap_zero w f) am_zero_left am_zero_left am_zero_left
  have ho := particle_tripod_read w kc ph rc fit block (zero o).1 (am_zero_right w rc) (zero o).1
  obtain ⟨i,j,_,_,ii,_,ij,_,_,star,sum,_⟩ := an_quarter w neg
  have ri := ad_axis w ii
  obtain ⟨u,_,_,_,bf,coord⟩ := particle_frame_make w am_unit ri
  obtain ⟨ue,uf⟩ := ap_coordinates w coord bf am_unit
  obtain ⟨v,uv⟩ := rev.1 u
  have fv := ((particle_reverse_pair w kc lp rev.1).mp rev uv pin e).mp ue
  have vf := ap_swap w fv am_star_one
  obtain ⟨d,ev,_⟩ := ap_total w e v
  have gap := particle_reverse_skew w kc lp rev cells u e v f i d uv pin uf ev
  have ve := ap_swap w ev (am_star_move w (am_star_rev w star) (an_unique w sum gap) am_refl)
  have left := particle_tripod_block w ue uf am_one_left am_one_left ii
  have right := particle_tripod_block w ve vf ii (am_one_right w ri) am_one_left
  have hu := particle_tripod_read w kc ph rc fit left neg (am_zero_right w rc) (zero i).1
  have hv := particle_tripod_read w kc ph rc fit right (an_swap w neg) (am_zero_right w rc) (zero i).1
  exact ⟨ho,u,v,i,uv,hu,hv,fun io => am_one_live w ((am_zero w ij).mpr (.inl io)),
    fun _ other => am_move w (sign_mul w neg sum) am_refl am_refl (am_star_congr w star other am_refl)⟩

#print axioms particle_tripod_probe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
