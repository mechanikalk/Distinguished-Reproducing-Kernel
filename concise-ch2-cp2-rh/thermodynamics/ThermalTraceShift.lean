import ThermalPairedReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The inverse shift p = 1 - 1/a has squared norm P with
    n P + g = n, where n is the squared norm of a and 1+g
    is the trace of a. Its partner reading is the cube of a. -/
theorem thermal_trace_shift (w : rw_marked Q e o f M D P)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (aa : ap_value Q e o a a n) (star : am_star Q e o a b)
    (tr : IntrinsicSum Q a b t) (gap : IntrinsicSum Q e g t) (pg : ro_positive Q e o g)
    (cube : hs_cube Q e o a z) :
    ro_positive Q e o n ∧ ∃ p q l, Aligned Q e p ∧ ap_value Q e o p p q ∧
      am_mul Q e o n q l ∧ IntrinsicSum Q g l n ∧
      ∀ u v, ap_value Q e o u v p → L u v z := by
  have group := an_group w
  have ra := am_star_axis w star
  have na : ¬ SameRow Q a o := by
    intro ao
    have bo := am_star_congr w star am_star_zero ao
    exact (ro_rise w (ro_unit w).1 pg gap).2 (am_trans (am_rev ((rc_add_zero w bo).mp tr)) ao)
  have pn : ro_positive Q e o n := ⟨ro_diag w aa,fun no => na ((ah_anisotropic w aa).mp no)⟩
  obtain ⟨_,ab',_⟩ := am_total w ra b
  have ab := am_move w ab' am_refl am_refl
    (ap_unique w (hs_pair_product w (am_star_rev w star) ab') aa)
  obtain ⟨k,rk,_,_,ak,_⟩ := am_inverse w ra na
  obtain ⟨p,rp,pk,_⟩ := ah_subtract w am_unit rk
  obtain ⟨q,pp,_⟩ := ap_total w p p
  obtain ⟨l,nq,_⟩ := am_total w aa.1 q
  obtain ⟨d,ap,_⟩ := am_total w ra p
  have ed := an_swap w (ag_distrib w pk ap ak (am_one_right w ra))
  have dd := aq_norm w pp ap star ab nq
  obtain ⟨c,_,dc,cd,_⟩ := am_star_total w (am_closed w ap rp)
  obtain ⟨_,ec'⟩ := group.reversible.toProbeSum.total e c
  have ec := (ag_rows w am_refl am_refl
    (am_star_congr w (ap_star_add w am_star_one dc ed ec') star am_refl)).mp ec'
  obtain ⟨_,prod,_⟩ := am_total w (am_star_axis w dc) c
  have dl := am_move w prod am_refl am_refl (ap_unique w (hs_pair_product w cd prod) dd)
  obtain ⟨_,ne⟩ := group.reversible.toProbeSum.total n e
  have tl := norm_difference w ed ec ab am_one_left tr am_one_left ne dl
  obtain ⟨_,gl⟩ := group.reversible.toProbeSum.total g l
  have eq := group.cancel (az_rotate w gap gl tl) (an_swap w ne) am_refl
  refine ⟨pn,p,q,l,rp,pp,nq,(ag_rows w am_refl am_refl eq).mp gl,?_⟩
  intro u v uv
  obtain ⟨y,cy,_⟩ := denominator_cube w rk
  have yz := zonal_cube_inverse w (am_reverse w ak) cy cube
  obtain ⟨i,pi'⟩ := group.reversible.onto p o
  obtain ⟨j,kk,kj⟩ := cy
  exact (lp u v z).mpr ⟨p,i,y,uv,pi',⟨k,j,ro_back w (an_swap w pk) pi',kk,kj⟩,.inr yz⟩

#print axioms thermal_trace_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
