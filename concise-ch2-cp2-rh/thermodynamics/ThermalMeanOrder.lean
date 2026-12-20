import ThermalDifference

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

/-- Reassociate three successive additions when the right pair
    has already been evaluated. -/
theorem thermal_regroup (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b x) (bc : IntrinsicSum Q b c y) (ay : IntrinsicSum Q a y z) :
    IntrinsicSum Q x c z :=
  an_swap w (az_rotate w (an_swap w bc) (an_swap w ab) (an_swap w ay))

/-- Starting from the average difference over k steps, extending
    by any positive number of steps strictly lowers the average.
    Both differences may be signed. No division is required. -/
theorem thermal_mean_order (w : rw_marked Q e o f M D P)
    (pu : ro_positive Q e o u) (nu : ¬ SameRow Q u e)
    (uk : rpow_at Q e o u k R) (ul : rpow_at Q e o u l S)
    (pk : ro_positive Q e o k) (cn : rc_count Q e o n) (nz : ¬ SameRow Q n o)
    (kn : IntrinsicSum Q k n l) (kx : am_mul Q e o k x p) (rp : IntrinsicSum Q R p e)
    (ly : am_mul Q e o l y q) (sq : IntrinsicSum Q S q e) :
    ro_less Q e o y x := by
  obtain ⟨d,ud⟩ := (an_group w).reversible.onto u e
  have rd := az_diff_axis w uk.1 am_unit ud
  have all : ∀ j, rc_count Q e o j → ∀ s T v h, IntrinsicSum Q k j s →
      rpow_at Q e o u s T → IntrinsicSum Q T v e → am_mul Q e o s x h →
      (SameRow Q j o ∧ SameRow Q v h) ∨ ro_less Q e o v h := by
    intro j cj
    refine rc_induct cj (fun i => ∀ s T v h, IntrinsicSum Q k i s →
      rpow_at Q e o u s T → IntrinsicSum Q T v e → am_mul Q e o s x h →
      (SameRow Q i o ∧ SameRow Q v h) ∨ ro_less Q e o v h) ?_ ?_
    · intro i io s T v h ki us tv sx
      have ks := (rc_add_zero w io).mp ki
      have rt := rpow_congr w uk us am_refl ks
      have vp := (an_group w).cancel tv ((ag_rows w rt am_refl am_refl).mp rp) am_refl
      exact .inl ⟨io,am_trans vp (am_congr w kx sx ks am_refl)⟩
    intro i m ci ih im s T v h km us tv sx
    obtain ⟨a,ki⟩ := (an_group w).reversible.toProbeSum.total k i
    have pa := ro_rise w (roc_nonnegative w ci) pk (an_swap w ki)
    have ca := count_add w (rpow_count uk) ci ki
    have ae := thermal_regroup w ki im km
    obtain ⟨b,_,ua,_⟩ := rpow_total w uk.1 ca
    obtain ⟨g,bg⟩ := (an_group w).reversible.onto b e
    obtain ⟨z,ax,_⟩ := am_total w (am_star_axis w (rc_self w ca)) x
    obtain ⟨c,db,_⟩ := am_total w rd b
    obtain ⟨t,ac,_⟩ := am_total w (ad_axis w ax) c
    have tg := thermal_last_difference w pu nu ud ua db ac bg pa.2
    have prev := ih a b g z ki ua bg ax
    have tz : ro_less Q e o t z := by
      rcases prev with same|lt
      · exact ro_lt_rows w tg am_refl same.2
      exact ro_trans w tg lt
    have cx := (ro_dilate w pa ac ax).mpr tz
    have tc := ad_right w (an_group w) ud ((rpow_step w ua ae).mp us) db am_one_left
    have gc : IntrinsicSum Q g c v := az_difference w bg tv tc
    have zx := ad_right w (an_group w) ae ax am_one_left sx
    obtain ⟨f',gx⟩ := (an_group w).reversible.toProbeSum.total g x
    have vf := (thermal_translate w gc gx).mp cx
    refine .inr ?_
    rcases prev with same|lt
    · exact ro_lt_rows w vf am_refl ((an_group w).single
        ((ag_rows w same.2 am_refl am_refl).mp gx) zx)
    exact ro_trans w vf ((thermal_translate w (an_swap w gx) (an_swap w zx)).mp lt)
  obtain ⟨h,lx,_⟩ := am_total w (ad_axis w ly) x
  have qh := (all n cn l S q h kn ul sq lx).resolve_left (fun z => nz z.1)
  have pl := ro_rise w (roc_nonnegative w cn) pk (an_swap w kn)
  exact (ro_dilate w pl ly lx).mpr qh

#print axioms thermal_regroup
#print axioms thermal_mean_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
