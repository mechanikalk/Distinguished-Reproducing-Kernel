import ParticleTurnsReturn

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

/-- Reversal of sign has no effect on the measured norm. -/
theorem particle_rephase_negative (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (ab : IntrinsicSum Q a b o)
    (na : NormAt Q e o a d) : NormAt Q e o b d := by
  obtain ⟨u,au,du⟩ := na
  have gb := sign_mul w neg ab
  obtain ⟨k,bk⟩ := scalar_norm w (am_closed w gb (am_star_axis w au))
  have ek := norm_mul w ⟨g,an_self w neg,sign_unit w neg⟩ ⟨u,au,du⟩ gb bk
  have kd := am_congr w ek am_one_left am_refl am_refl
  obtain ⟨l,bl,mul⟩ := bk
  exact ⟨l,bl,am_move w mul am_refl am_refl kd⟩

/-- In a unit frame, equal and opposite diagonal coordinates imply
    equality of the two remaining norms. Read the latter as signed areas. -/
theorem particle_rephase_length (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (uf : wa Q e f o u f a) (ve : wa Q e f o v e a)
    (ue : wa Q e f o u e i) (vf : wa Q e f o v f k) :
    ∃ p, NormAt Q e o i p ∧ NormAt Q e o k p := by
  have basis := particle_primitive_basis w
  have swapped : PlaneFrame Q e o e f e :=
    ⟨basis.1,basis.2.2.1,basis.2.1,ap_swap w basis.2.2.2 am_star_zero⟩
  obtain ⟨d,ad⟩ := scalar_norm w (wa_aligned w uf)
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  obtain ⟨j,ij,_⟩ := (an_group w).inverse i
  obtain ⟨p,dp⟩ := (an_group w).reversible.onto d e
  have jp := particle_turns_complement w basis dp uu (wa_read w uf)
    (wa_other w (wa_flip w ue ij)) ad
  exact ⟨p,particle_rephase_negative w neg (an_swap w ij) jp,
    particle_turns_complement w swapped dp vv (wa_other w (wa_flip w ve ab))
      (wa_read w vf) (particle_rephase_negative w neg ab ad)⟩

#print axioms particle_rephase_negative
#print axioms particle_rephase_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
