import AbcMass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c h i j k l n r s x y z : X}

/-- A label whose hth power reaches the radical gives a strict
    exception at index kh, since r^(kh+1) ≤ (j r^k)^h < c^(kh). -/
theorem abc_mass_power (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (ck : rpow_at Q e o c k x) (rk : rpow_at Q e o r k y)
    (jy : am_mul Q e o j y z) (zx : Smaller Q e o z x)
    (jH : rpow_at Q e o j h s) (nh : ¬ SameRow Q h o) (rs : Within Q e o r s)
    (kh : am_mul Q e o k h i) (il : IntrinsicSum Q i e l) :
    ∃ u v, rpow_at Q e o c i u ∧ rpow_at Q e o r l v ∧ Smaller Q e o v u := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  have hx := abc_power_count w hc ck
  have nx := abc_power_live w hc nc ck
  have hy := abc_power_count w hr rk
  have ny := abc_power_live w hr nr rk
  have hh := rpow_count jH
  obtain ⟨u,xu,hu,_⟩ := abc_power w hx nx hh
  obtain ⟨t,yt,ht,_⟩ := abc_power w hy ny hh
  obtain ⟨v,hv,rt⟩ := cd_mul w hr ht
  obtain ⟨g,_,st⟩ := cd_mul w (abc_power_count w hj jH) ht
  have zg := (rpow_product w jy jH yt).mpr st
  have gu := abc_power_strict w (count_mul w hj hy jy) (aq_live w jy nj ny) hx nx zx nh zg xu
  have vg := abc_mul_mono w hr ht rs (abc_within_self w t) rt st
  exact ⟨u,v,abc_power_iterate w ck xu kh,rpow_succ (abc_power_iterate w rk yt kh) il rt,
    (abc_order w hu hv).resolve_left (fun uv => read_no_back w gu (within_trans w uv vg))⟩

#print axioms abc_mass_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
