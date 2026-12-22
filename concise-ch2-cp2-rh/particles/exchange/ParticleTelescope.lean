import ParticleIncrements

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

/-- Extract an entry of the measured action with its inner
    difference displayed. The multiplier comes from the next count. -/
theorem particle_entry_read (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (kr : IntrinsicSum Q k e r)
    (kb : am_mul Q e o k b c) (ja : am_mul Q e o j a i)
    (entry : FluxEntry Q e o e g j k a b z) :
    ∃ h, IntrinsicSum Q c h i ∧ am_mul Q e o r h z := by
  obtain ⟨_,_,_,_,_,h,_,_,ks,kb',ja',uc,vi,uh,vp,sh⟩ := entry
  have same := am_congr w uc am_one_left am_refl (am_congr w kb' kb am_refl am_refl)
  have vi' := am_move w vi am_refl (am_congr w ja' ja am_refl am_refl) am_refl
  have iv := ad_right w (an_group w) neg am_one_left vi' am_zero_left
  exact ⟨h,(ag_rows w same am_refl (an_unique w vp (an_swap w iv))).mp uh,
    am_move w sh ((an_group w).single ks kr) am_refl am_refl⟩

/-- The two inner differences and both endpoints of the flux.
    The derivative coefficients are b, R = 2c, and S = 3d. -/
theorem particle_flux_differences (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (five : IntrinsicSum Q k e l) (neg : IntrinsicSum Q e g o)
    (rc : am_mul Q e o r c R) (td : am_mul Q e o t d S)
    (rb : am_mul Q e o r b B)
    (law : FluxAction Q e o e g r t k a b c d A E F G) :
    ∃ i j, IntrinsicSum Q A B o ∧ IntrinsicSum Q R i b ∧ IntrinsicSum Q S j R ∧
      am_mul Q e o t i E ∧ am_mul Q e o k j F ∧ am_mul Q e o l S G := by
  have rk := am_star_axis w (rc_self w (rc_succ (rc_succ (rc_succ (count_one w) two) three) four))
  obtain ⟨_,bz,rz⟩ := particle_entry_read w neg two am_one_left am_zero_left law.1
  obtain ⟨i,ri,ti⟩ := particle_entry_read w neg three rc am_one_left law.2.1
  obtain ⟨j,sj,kj⟩ := particle_entry_read w neg four td rc law.2.2.1
  obtain ⟨_,os,lz⟩ := particle_entry_read w neg five (am_zero_right w rk) td law.2.2.2
  exact ⟨i,j,ag_distrib w (an_swap w bz) rz rb (am_zero_right w (ad_axis w rb)),ri,sj,ti,kj,
    am_move w lz am_refl ((rc_add_zero w am_refl).mp (an_swap w os)) am_refl⟩

/-- The contribution of one adjacent difference to a running sum.
    This is the cancellation used twice at the last report. -/
theorem particle_telescope (w : rw_marked Q e o f M D₀ P)
    (next : IntrinsicSum Q m e n) (ai : IntrinsicSum Q a i b)
    (mb : am_mul Q e o m b x) (na : am_mul Q e o n a y) (ni : am_mul Q e o n i z)
    (px : IntrinsicSum Q p x u) (pz : IntrinsicSum Q p z q)
    (ub : IntrinsicSum Q u b v) : IntrinsicSum Q q y v := by
  obtain ⟨_,nb,_⟩ := am_total w (ad_axis w na) b
  exact particle_regroup w pz (ag_distrib w (an_swap w ai) ni na nb)
    (az_rotate w px (ad_right w (an_group w) next mb am_one_left nb) ub)

#print axioms particle_entry_read
#print axioms particle_flux_differences
#print axioms particle_telescope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
