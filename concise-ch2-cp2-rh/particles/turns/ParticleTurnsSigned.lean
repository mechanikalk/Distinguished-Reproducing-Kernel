import ParticleTurnsNorm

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

/-- Evaluate the critical gap twice at the negative centered weight.
    The opposite input is the positive third. This determines the
    ordinary square of the inverse without a convention on a root. -/
theorem particle_turns_signed (w : rw_marked Q e o f M D₀ P)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t) (sh : am_mul Q e o s h e)
    (td : am_mul Q e o t d e) (dl : IntrinsicSum Q d l o) :
    am_mul Q e o s s l := by
  have hs := am_reverse w sh
  have nh : ¬ SameRow Q h o := fun z => am_one_live w ((am_zero w hs).mpr (.inl z))
  obtain ⟨u,hl,_⟩ := am_total w (ad_axis w hs) l
  have hu := particle_closure_gap w phases gap norm (an_swap w dl) hl td
  have us := (am_cancel w nh hu hs).mpr am_refl
  exact particle_reassociate w sh (am_move w hl am_refl am_refl us) am_one_left

/-- Both diagonal entries have the same ordinary square. They
    are each other's conjugates, so their product is positive. -/
theorem particle_turns_opposite (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (ns : ¬ SameRow Q s o)
    (dl : IntrinsicSum Q d l o) (sd : NormAt Q e o s d)
    (ss : am_mul Q e o s s l) (sk : IntrinsicSum Q s k o) :
    am_star Q e o s k ∧ am_mul Q e o k k l := by
  have gs := sign_mul w neg sk
  have prod := raq_cross w gs ss (sign_mul w neg (an_swap w dl))
  obtain ⟨b,sb,sb'⟩ := sd
  have bk := (am_cancel w ns sb' prod).mpr am_refl
  exact ⟨am_star_move w sb am_refl bk,rr_square_product w (sign_unit w neg) ss gs am_one_left⟩

#print axioms particle_turns_signed
#print axioms particle_turns_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
