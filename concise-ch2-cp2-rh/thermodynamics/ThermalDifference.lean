import ThermalAccumulation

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

/-- Translation preserves strict comparison on the recovered axis. -/
theorem thermal_translate (w : rw_marked Q e o f M D P)
    (xy : IntrinsicSum Q x y z) (xt : IntrinsicSum Q x t u) :
    ro_less Q e o y t ↔ ro_less Q e o z u := by
  constructor
  · rintro ⟨d,pd,yd⟩
    obtain ⟨a,zd⟩ := (an_group w).reversible.toProbeSum.total z d
    have au := (an_group w).single (az_rotate w xy yd zd) xt
    exact ⟨d,pd,(ag_rows w am_refl am_refl au).mp zd⟩
  rintro ⟨d,pd,zd⟩
  obtain ⟨a,yd⟩ := (an_group w).reversible.toProbeSum.total y d
  have ab := (an_group w).cancel (az_rotate w xy yd zd) xt am_refl
  exact ⟨d,pd,(ag_rows w am_refl am_refl ab).mp yd⟩

/-- Consecutive differences of the power readings differ by
    x(1-u)². The proof works on both sides of the unit. -/
theorem thermal_strict_difference (w : rw_marked Q e o f M D P)
    (pu : ro_positive Q e o u) (nu : ¬ SameRow Q u e) (px : ro_positive Q e o x)
    (ud : IntrinsicSum Q u d e) (ux : am_mul Q e o u x y)
    (dx : am_mul Q e o d x c) (dy : am_mul Q e o d y t) :
    ro_less Q e o t c := by
  have star := ro_difference w (ro_self w pu.1) (ro_self w (ro_unit w).1) ud
  have nd : ¬ SameRow Q d o := fun dz => nu ((rc_add_zero w dz).mp ud)
  obtain ⟨a,dd,_⟩ := am_total w (ad_axis w dx) d
  have pa : ro_positive Q e o a := ⟨ro_diag w (hs_pair_product w star dd),
    fun zero => ((am_zero w dd).mp zero).elim nd nd⟩
  obtain ⟨b,dc,_⟩ := am_total w (ad_axis w dx) c
  have ax := am_compose w dd dx dc
  have uc := raq_cross w dx ux dy
  exact ⟨b,ro_times w pa px ax,ad_right w (an_group w) ud uc dc am_one_left⟩

/-- For every positive count k, k(1-u)u^k is strictly below
    1-u^k. The induction uses only the preceding square identity. -/
theorem thermal_last_difference (w : rw_marked Q e o f M D P)
    (pu : ro_positive Q e o u) (nu : ¬ SameRow Q u e)
    (ud : IntrinsicSum Q u d e) (uk : rpow_at Q e o u k R)
    (dr : am_mul Q e o d R c) (kc : am_mul Q e o k c t)
    (rp : IntrinsicSum Q R p e) (nk : ¬ SameRow Q k o) :
    ro_less Q e o t p := by
  refine rpow_induct uk (fun j x => ∀ c t p, am_mul Q e o d x c → am_mul Q e o j c t →
    IntrinsicSum Q x p e → ¬ SameRow Q j o → ro_less Q e o t p) ?_ ?_ c t p dr kc rp nk
  · exact fun _ _ jo _ _ _ _ _ _ _ nj => False.elim (nj jo)
  intro j s x y uj ih js ux c' t' q dy sc yq _
  obtain ⟨a,dx,_⟩ := am_total w (ad_axis w dr) x
  obtain ⟨b,ja,_⟩ := am_total w (am_star_axis w (rc_self w (rpow_count uj))) a
  obtain ⟨g,xg⟩ := (an_group w).reversible.onto x e
  obtain ⟨h,sa,_⟩ := am_total w (ad_axis w sc) a
  have ab := an_swap w (ad_right w (an_group w) js ja am_one_left sa)
  have ya := ad_right w (an_group w) ud ux dx am_one_left
  have ag : IntrinsicSum Q a g q := by
    obtain ⟨l,al⟩ := (an_group w).reversible.toProbeSum.total a g
    exact (ag_rows w am_refl am_refl ((an_group w).cancel (az_rotate w ya al xg) yq am_refl)).mp al
  have ps := ro_rise w (roc_nonnegative w (rpow_count uj)) (ro_unit w) js
  have th := (ro_dilate w ps sc sa).mp
    (thermal_strict_difference w pu nu (rpow_positive w pu uj) ud ux dx dy)
  rcases ro_cases w j with zero|live
  · have bo := (am_zero w ja).mpr (.inl zero)
    have xe := (rpow_zero_iff w uj.1 zero).mp uj
    have go := (an_group w).cancel xg ((rc_add_zero w am_refl).mpr xe) am_refl
    have hq := (an_group w).single ((ag_rows w am_refl (am_trans bo (am_rev go)) am_refl).mp ab) ag
    exact ro_lt_rows w th am_refl hq
  exact ro_trans w th ((thermal_translate w ab ag).mp (ih a b g dx ja xg live))

#print axioms thermal_translate
#print axioms thermal_strict_difference
#print axioms thermal_last_difference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
