import ParticleGradingReturn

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
variable {e o f j q r s v x z J : X}

/-- Every count occurs on a shell with a joint quadrance and spread reading. -/
theorem particle_contrast_shell (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (cj : rc_count Q e o j) :
    ∃ x q s, ap_value Q e o x x j ∧ hs_read Q e o true e x e o q s := by
  obtain ⟨k,ej⟩ := (an_group w).reversible.toProbeSum.total e j
  obtain ⟨x,s,_,_,_,xx,_,⟨q,read⟩,_⟩ := thermal_curve_at w kc lp (roc_nonnegative w cj) ej
  exact ⟨x,q,s,xx,read⟩

/-- A spread is critical exactly on the unit shell. Positivity makes
    the spread self-adjoint, so criticality also characterizes the half. -/
theorem particle_contrast_critical (w : rw_marked Q e o f M D₀ P)
    (xx : ap_value Q e o x x j) (read : hs_read Q e o true e x e o q s) :
    (Critical Q e o s ↔ SameRow Q j e) ∧ (Critical Q e o s ↔ IntrinsicSum Q s s e) := by
  obtain ⟨k,ej⟩ := (an_group w).reversible.toProbeSum.total e j
  obtain ⟨nk,qs,ks,kq⟩ := (zonal_coordinate (sign:=true) w xx am_refl ej).mp read
  have pk := ro_rise w (ro_diag w xx) (ro_unit w) (an_swap w ej)
  have ps := inverse_positive w pk ks
  have line := line_at w (ro_self w ps.1)
  refine ⟨line.trans ?_,line⟩
  constructor
  · intro ss
    exact (am_cancel w nk kq ks).mp ((an_group w).cancel (an_swap w qs) ss am_refl)
  intro je
  exact (ag_rows w ((am_cancel w nk kq ks).mpr je) am_refl am_refl).mp qs

/-- The contrast z is determined by z + J q = s. Multiplying J q by
    the shell denominator gives half the diagonal. Thus the contrast
    vanishes exactly at two and equals the square of the half at criticality. -/
theorem particle_contrast_values (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (half : IntrinsicSum Q J J e)
    (xx : ap_value Q e o x x j) (read : hs_read Q e o true e x e o q s)
    (jq : am_mul Q e o J q v) (zv : IntrinsicSum Q z v s) :
    (SameRow Q z o ↔ SameRow Q j r) ∧ (Critical Q e o s → am_mul Q e o J J z) := by
  have law := an_group w
  obtain ⟨k,ej⟩ := law.reversible.toProbeSum.total e j
  obtain ⟨nk,qs,ks,kq⟩ := (zonal_coordinate (sign:=true) w xx am_refl ej).mp read
  constructor
  · obtain ⟨p,kv,_⟩ := am_total w (ad_axis w ks) v
    have jp := raq_cross w kq jq kv
    have pp := ad_right w law half jp jp am_one_left
    constructor
    · intro zo
      have vs := (rc_add_zero w zo).mp (an_swap w zv)
      have pe := (am_cancel w nk kv ks).mp vs
      exact law.single ((ag_rows w pe pe am_refl).mp pp) two
    intro jr
    have vs := (am_cancel w nk kv ks).mpr (ri_half_unique w pp two jr)
    have zero := law.reversible.toProbeSum.zero (ra_origin w)
    exact law.cancel (an_swap w zv) (zero v).2 (am_rev vs)
  intro critical
  have ss := (particle_contrast_critical w xx read).2.mp critical
  have sj := ri_half_unique w ss half am_refl
  have qs' := law.cancel (an_swap w qs) ss am_refl
  have jj := am_move w jq am_refl (am_trans qs' sj) am_refl
  have vv := ad_right w law half jj jj am_one_left
  exact am_move w jj am_refl am_refl (law.cancel vv (an_swap w zv) (am_rev sj))

/-- The square reading also detects criticality. Doubling the contrast
    equation gives J + q = s + s. Adding s and using q + s = e identifies
    three copies of J with three copies of s. The third count is live. -/
theorem particle_contrast_square (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (half : IntrinsicSum Q J J e)
    (xx : ap_value Q e o x x j) (read : hs_read Q e o true e x e o q s)
    (jq : am_mul Q e o J q v) (zv : IntrinsicSum Q z v s) :
    Critical Q e o s ↔ am_mul Q e o J J z := by
  refine ⟨(particle_contrast_values w two half xx read jq zv).2,?_⟩
  intro jj
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  obtain ⟨_,ej⟩ := add e j
  obtain ⟨_,qs,_⟩ := (zonal_coordinate (sign:=true) w xx am_refl ej).mp read
  have zz := ad_right w law half jj jj am_one_left
  have vv := ad_right w law half jq jq am_one_left
  obtain ⟨a,ss⟩ := add s s
  obtain ⟨_,sum⟩ := add a s
  have je := az_rotate w (raq_medial w zv zv zz vv ss) qs sum
  obtain ⟨t,three⟩ := add r e
  have cr := rc_succ (count_one w) two
  have rt := am_star_axis w (rc_self w (rc_succ cr three))
  obtain ⟨_,ts,_⟩ := am_total w rt s
  obtain ⟨_,tj,_⟩ := am_total w rt J
  have us := law.single (ad_right w law three ((ri_double w two).mpr ss) am_one_left ts) sum
  have uj := law.single (ad_right w law three ((ri_double w two).mpr half) am_one_left tj) (an_swap w je)
  have sj := (am_cancel w (roc_live w cr three) ts tj).mpr (am_trans us (am_rev uj))
  exact (particle_contrast_critical w xx read).2.mpr ((ag_rows w sj sj am_refl).mpr half)

#print axioms particle_contrast_shell
#print axioms particle_contrast_critical
#print axioms particle_contrast_values
#print axioms particle_contrast_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
