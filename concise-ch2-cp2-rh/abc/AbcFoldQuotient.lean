import AbcFoldPower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d g i q t u v x y z : X}

/-- The two difference readings force the successor quotient to be
    x + vq. The nonzero gap is cancelled only after both products
    have been compared at the same output. -/
theorem abc_fold_quotient_step (w : rw_marked Q e o f M D P)
    {X' Y Z R : X} (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (ug : IntrinsicSum Q u g v) (xy : IntrinsicSum Q x y z)
    (gq : am_mul Q e o g q y) (vq : am_mul Q e o v q t)
    (ux : am_mul Q e o u x X') (vz : am_mul Q e o v z Z)
    (XY : IntrinsicSum Q X' Y Z) (gR : am_mul Q e o g R Y) :
    IntrinsicSum Q x t R := by
  have law := an_group w
  have axis := cd_axis w hg
  obtain ⟨A,gx,_⟩ := am_total w axis x
  obtain ⟨B,vx,_⟩ := am_total w (ad_axis w vq) x
  obtain ⟨C,vy,_⟩ := am_total w (ad_axis w vq) y
  obtain ⟨r,xt⟩ := law.reversible.toProbeSum.total x t
  obtain ⟨s,gr,_⟩ := am_total w axis r
  have AC := ag_distrib w xt gx (raq_cross w vq gq vy) gr
  have Xs := az_rotate w (ad_right w law ug ux gx vx) AC (ag_distrib w xy vx vy vz)
  have rR := (am_cancel w ng gr gR).mpr (law.cancel Xs XY am_refl)
  exact (ag_rows w am_refl am_refl rR).mp xt

/-- For u + g = v and gq = v^d − u^d, multiplication by u gives
    uq congruent to d times u^d modulo every positive divisor of g.
    The recurrence also handles degree zero and a zero lower input. -/
theorem abc_fold_quotient (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (ug : IntrinsicSum Q u g v) (ux : rpow_at Q e o u d x) (vz : rpow_at Q e o v d z)
    (xy : IntrinsicSum Q x y z) (hq : rc_count Q e o q) (gq : am_mul Q e o g q y)
    (uq : am_mul Q e o u q a) (dx : am_mul Q e o d x b)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (ig : CountDvd Q e o i g) :
    CongruentCount Q e o i a b := by
  have hv := count_add w hu hg ug
  have law := an_group w
  obtain ⟨k,hk,ik⟩ := ig
  have vu := residue_symm (residue_add_multiple w hu hi ni hk ik ug)
  have uv := residue_add_multiple w hu hg ng (count_one w) (am_one_right w (cd_axis w hg)) ug
  let S := fun j r => ∀ s h p A B, rpow_at Q e o v j s → IntrinsicSum Q r h s →
    rc_count Q e o p → am_mul Q e o g p h → am_mul Q e o u p A → am_mul Q e o j r B →
    CongruentCount Q e o i A B
  refine rpow_induct ux S ?_ ?_ z y q a b vz xy hq gq uq dx
  · intro j r jo re s h p A B vs rh hp gp up jr
    have se := (rpow_zero_iff w (cd_axis w hv) jo).mp vs
    have ho := law.cancel rh (law.reversible.toProbeSum.zero (ra_origin w) r).2
      (am_trans se (am_rev re))
    have po := ((am_zero w gp).mp ho).resolve_left ng
    have Ao := (am_zero w up).mpr (.inr po)
    have Bo := (am_zero w jr).mpr (.inl jo)
    exact residue_of_row w hi ni (count_mul w hu hp up) (am_trans Ao (am_rev Bo))
  intro j l r R ur prev jl uR Z Y P' A B vZ RY _ gP uP lR
  obtain ⟨s,_,vs,_⟩ := rpow_total w (cd_axis w hv) (rpow_count ur)
  obtain ⟨h,hh,rh⟩ := abc_power_mono w hu hv ⟨g,hg,ug⟩ ur vs
  obtain ⟨p,hp,gp⟩ := residue_gap_dvd w hg hh rh (abc_fold_modpow w hg ng uv ur vs)
  obtain ⟨a',ha',up⟩ := cd_mul w hu hp
  obtain ⟨b',hb',jr⟩ := cd_mul w (rpow_count ur) (abc_power_count w hu ur)
  have same := prev s h p a' b' vs rh hp gp up jr
  obtain ⟨t,_,vp⟩ := cd_mul w hv hp
  have rt := abc_fold_quotient_step w hg ng ug rh gp vp uR ((rpow_step w vs jl).mp vZ) RY gP
  obtain ⟨C,_,va⟩ := cd_mul w hv ha'
  obtain ⟨D',_,ub⟩ := cd_mul w hu hb'
  have RC := ag_distrib w rt uR (raq_cross w vp up va) uP
  have DR := ad_right w law jl (raq_cross w uR jr ub) am_one_left lR
  exact residue_add_right w hi ni (residue_mul w hi ni vu same va ub)
    (count_mul w hu (abc_power_count w hu ur) uR) (an_swap w RC) DR

#print axioms abc_fold_quotient_step
#print axioms abc_fold_quotient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
