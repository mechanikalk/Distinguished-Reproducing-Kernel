import ParticleRephasePhase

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

/-- Transfer the skew and half-norm relations from the aligned
    reading to the original two endpoints. -/
theorem particle_rephase_endpoints (w : rw_marked Q e o f M D₀ P)
    (mn : am_star Q e o m n) (prod : am_mul Q e o m n e)
    (mi : am_mul Q e o m i c) (nk : am_mul Q e o n k c)
    (good : ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e) :
    ∃ u p, am_star Q e o i u ∧ IntrinsicSum Q u k o ∧
      am_mul Q e o i u p ∧ am_mul Q e o r p e := by
  obtain ⟨b,p,cb,opp,cp,rp⟩ := good
  have nc := particle_reassociate w (am_reverse w prod) mi am_one_left
  have mc := particle_reassociate w prod nk am_one_left
  obtain ⟨u,mb,_⟩ := am_total w (ad_axis w prod) b
  exact ⟨u,p,ac_star_product w (am_star_rev w mn) cb nc mb,
    ag_distrib w (an_swap w opp) mb mc (am_zero_right w (ad_axis w prod)),
    aq_quad w (am_reverse w prod) cp nc mb am_one_left,rp⟩

/-- Conversely a single value of norm one half fixes a unique
    relative phase from any selected symmetric seed. Conjugacy
    then forces the other endpoint to follow the inverse phase. -/
theorem particle_rephase_match (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r)
    (good : ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e)
    (hit : ∃ u p, am_star Q e o i u ∧ IntrinsicSum Q u k o ∧
      am_mul Q e o i u p ∧ am_mul Q e o r p e) :
    ∃ m n, am_star Q e o m n ∧ am_mul Q e o m n e ∧ am_mul Q e o m c i ∧
      am_mul Q e o n c k ∧ ∀ a, am_mul Q e o a c i → SameRow Q a m := by
  obtain ⟨b,p,cb,opp,cp,rp⟩ := good
  obtain ⟨u,q,iu,uk,iq,rq⟩ := hit
  have qp := (am_cancel w (ri_two_live w two) rq rp).mpr am_refl
  obtain ⟨m,⟨n,mn,prod⟩,mc⟩ := particle_rephase_ratio w
    (i:=c) (k:=i) ⟨b,cb,cp⟩ ⟨u,iu,am_move w iq am_refl am_refl qp⟩
  obtain ⟨v,nb,_⟩ := am_total w (ad_axis w (am_reverse w prod)) b
  have vu := am_star_congr w (ac_star_product w mn cb mc nb) iu am_refl
  have nu := am_move w nb am_refl am_refl vu
  obtain ⟨z,nc,_⟩ := am_total w (ad_axis w nu) c
  have uz := ag_distrib w (an_swap w opp) nu nc (am_zero_right w (ad_axis w nu))
  have live : ¬ SameRow Q c o :=
    fun co => am_one_live w ((am_zero w rp).mpr (.inr ((am_zero w cp).mpr (.inl co))))
  exact ⟨m,n,mn,prod,mc,am_move w nc am_refl am_refl (an_unique w uz uk),
    fun _ ac => particle_action_cancel w live ac mc⟩

#print axioms particle_rephase_endpoints
#print axioms particle_rephase_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
