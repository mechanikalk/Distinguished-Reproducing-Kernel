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

/-- For a unit norm determinant, any square root has unit norm.
    Its central motion supplies that same gain on every quadratic. -/
theorem particle_turns_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (norm : NormAt Q e o D e) :
    ∃ S', TableAction K S' ∧ PlaneDet Q e o f S' D ∧
      (∀ H', PowerSpace Q e o K r H' → MotionGain Q e o S' H' D) ∧
      ∀ x y u v, S' x u → S' y v → wa Q e f o x y e → wa Q e f o u v D := by
  obtain ⟨c,dc,unit⟩ := norm
  obtain ⟨a,ra,aa⟩ := rr_root w (ad_axis w unit)
  obtain ⟨b,_,ab,_⟩ := am_star_total w ra
  obtain ⟨p,prod,_⟩ := am_total w ra b
  have pp := rr_square_product w aa (rr_square_star w aa ab dc) prod unit
  have ep := (an_order_two w pp).resolve_right
    (fun neg => am_one_live w (ro_proper w (ro_unit w).1 (rr_norm w ab prod) neg).1)
  have one := am_move w prod am_refl am_refl (am_rev ep)
  have self : Equivalent (am_mul Q e o a) (am_mul Q e o a) := fun _ _ => Iff.rfl
  have ck := (hs_phase_central w kc lp ab one self).1
  have det : ∀ x y u v, am_mul Q e o a x u → am_mul Q e o a y v →
      wa Q e f o x y e → wa Q e f o u v D :=
    fun _ _ _ _ xu yv xy => area_scale_right w (wa_scale w xy xu (am_one_right w ra)) yv aa
  obtain ⟨u,eu⟩ := ck.total e
  obtain ⟨v,fv⟩ := ck.total f
  exact ⟨_,ck,⟨u,v,eu,fv,det e f u v eu fv (wa_unit w)⟩,
    fun _ ph => particle_joint_scalar_gain w kc two three self ph (rpow_succ (rpow_one w ra) two aa),det⟩

theorem particle_turns_chain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (first : MotionGain Q e o R' H' a) (second : MotionGain Q e o S' H' D)
    (Da : am_mul Q e o D a A) :
    MotionGain Q e o (Chain R' S') H' A := by
  rintro x z i k ⟨y,xy,yz⟩ xi zk
  obtain ⟨j,yj⟩ := (particle_span w kc two three ph.1 y).1
  exact am_compose w Da (first x y i j xy xi yj) (second y z j k yz yj zk)

#print axioms particle_turns_phase
#print axioms particle_turns_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
