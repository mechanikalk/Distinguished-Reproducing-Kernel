import ParticleClosureReturn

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

/-- A perpendicular reversal pinned at the two frame points recovers the
    original pairing by taking area with the reversed second input. -/
theorem particle_turns_pair (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e)
    (pin : Z' e f)
    (yv : Z' y v) : wa Q e f o x v a ↔ ap_value Q e o x y a := by
  obtain ⟨i,j,ri,rj,_,jf,sum⟩ := particle_frame_at w x
  obtain ⟨u,ey,_⟩ := ap_total w e y
  obtain ⟨l,fy,_⟩ := ap_total w f y
  have vf := ((particle_reverse_pair w kc lp rev.1).mp rev pin yv u).mp ey
  obtain ⟨b,ve,_⟩ := ap_total w v e
  obtain ⟨h,ev,_⟩ := ap_total w e v
  obtain ⟨k,yf,_⟩ := ap_total w y f
  have hk := particle_reverse_skew w kc lp rev cells e y f v h k pin yv ev yf
  obtain ⟨m,bl⟩ := (an_group w).reversible.toProbeSum.total b l
  have om := ap_star_add w (aq_star w ev ve) (aq_star w yf fy) hk bl
  have zero := am_star_congr w om am_star_zero am_refl
  have fl := wa_flip w (wa_first w ve) ((ag_rows w am_refl am_refl zero).mp bl)
  obtain ⟨p,iu,_⟩ := am_total w ri u
  obtain ⟨q,jl,_⟩ := am_total w rj l
  obtain ⟨s,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  have area := wa_add w (wa_scale w (wa_second w vf) (am_one_right w ri) iu)
    (wa_scale w fl jf jl) sum pq
  have pair := ap_add w (ap_linear w ey (am_one_right w ri) iu) (ap_linear w fy jf jl) sum pq
  exact ⟨fun d => ap_compat w pair am_refl am_refl (wa_unique w area d),
    fun d => wa_compat w area am_refl am_refl (ap_unique w pair d)⟩

/-- Reversing both arguments conjugates signed area. -/
theorem particle_turns_conjugate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e)
    (pin : Z' e f)
    (xu : Z' x u) (yv : Z' y v) (xy : wa Q e f o x y a) (ab : am_star Q e o a b) :
    wa Q e f o u v b := by
  obtain ⟨z,uz⟩ := rev.1 u
  have xz := (particle_reverse_square w kc lp rev).mp cells x u z xu uz
  obtain ⟨_,ac,_⟩ := (an_group w).inverse a
  have yz := area_scale_right w (wa_flip w xy ac) (sign_mul w neg xz) (sign_mul w neg (an_swap w ac))
  have yu := (particle_turns_pair w kc lp rev cells pin uz).mp yz
  exact (particle_turns_pair w kc lp rev cells pin yv).mpr (ap_swap w yu ab)

#print axioms particle_turns_pair
#print axioms particle_turns_conjugate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
