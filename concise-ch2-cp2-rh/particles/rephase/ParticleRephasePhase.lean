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

/-- A scalar of unit norm has a square root of unit norm. -/
theorem particle_rephase_root (w : rw_marked Q e o f M D₀ P)
    (norm : NormAt Q e o m e) :
    ∃ a, NormAt Q e o a e ∧ am_mul Q e o a a m := by
  obtain ⟨n,mn,unit⟩ := norm
  obtain ⟨a,ra,aa⟩ := rr_root w (ad_axis w unit)
  obtain ⟨b,_,ab,_⟩ := am_star_total w ra
  obtain ⟨p,prod,_⟩ := am_total w ra b
  have pp := rr_square_product w aa (rr_square_star w aa ab mn) prod unit
  have ep := (an_order_two w pp).resolve_right
    (fun neg => am_one_live w (ro_proper w (ro_unit w).1 (rr_norm w ab prod) neg).1)
  exact ⟨a,⟨b,ab,am_move w prod am_refl am_refl (am_rev ep)⟩,aa⟩

/-- Equal norms give a phase taking the first entry to the second.
    Both entries may be zero. -/
theorem particle_rephase_ratio (w : rw_marked Q e o f M D₀ P)
    (ip : NormAt Q e o i p) (kp : NormAt Q e o k p) :
    ∃ a, NormAt Q e o a e ∧ am_mul Q e o a i k := by
  rcases hs_row_cases w i o with h|h
  · have ko := (norm_zero w kp).mp ((norm_zero w ip).mpr h)
    exact ⟨e,⟨e,am_star_one,am_one_left⟩,am_move w am_one_left am_refl am_refl (am_trans h (am_rev ko))⟩
  have np : ¬ SameRow Q p o := fun po => h ((norm_zero w ip).mp po)
  have ri : Aligned Q e i := by
    obtain ⟨_,star,_⟩ := ip
    exact am_star_axis w star
  have rk : Aligned Q e k := by
    obtain ⟨_,star,_⟩ := kp
    exact am_star_axis w star
  obtain ⟨a,ai⟩ := ap_divide w ri rk h
  obtain ⟨d,ad⟩ := scalar_norm w (ad_axis w ai)
  have dp := norm_mul w ad ip ai kp
  have rp : Aligned Q e p := by
    obtain ⟨_,star,prod⟩ := ip
    exact am_closed w prod (am_star_axis w (am_star_rev w star))
  have de := (am_cancel w np (aq_comm w dp rp) (am_one_right w rp)).mpr am_refl
  obtain ⟨b,ab,prod⟩ := ad
  exact ⟨a,⟨b,ab,am_move w prod am_refl am_refl de⟩,ai⟩

/-- Opposite phases on the two squared terms bring the endpoint
    values to a common row. -/
theorem particle_rephase_half (w : rw_marked Q e o f M D₀ P)
    (ip : NormAt Q e o i p) (kp : NormAt Q e o k p) :
    ∃ m n c, am_star Q e o m n ∧ am_mul Q e o m n e ∧
      am_mul Q e o m i c ∧ am_mul Q e o n k c := by
  obtain ⟨d,nd,di⟩ := particle_rephase_ratio w ip kp
  obtain ⟨m,⟨n,mn,unit⟩,mm⟩ := particle_rephase_root w nd
  obtain ⟨c,mi,_⟩ := am_total w (ad_axis w mm) i
  have mc := particle_reassociate w mm mi di
  exact ⟨m,n,c,mn,unit,mi,particle_reassociate w (am_reverse w unit) mc am_one_left⟩

#print axioms particle_rephase_root
#print axioms particle_rephase_ratio
#print axioms particle_rephase_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
