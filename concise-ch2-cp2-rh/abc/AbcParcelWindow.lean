import AbcParcelTree

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {B E H W U V Y Z K L : X}

/-- With h = 3t, the two adjacent bases enclosing Y give simultaneously
    the upper bound W³ ≤ Y on the discarded factors and a ceiling
    (B+1)^(2h) for every factor of a sum of height at most Y². -/
theorem abc_parcel_window (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (len : CountLength Q e o s t)
    (tt : IntrinsicSum Q t t i) (it : IntrinsicSum Q i t h)
    (hh : IntrinsicSum Q h h m) (tm : IntrinsicSum Q t m n) (dn : rpow_at Q e o d n K)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o) (YY : am_mul Q e o Y Y Z) :
    ∃ W U V, rc_count Q e o W ∧ am_mul Q e o W W U ∧ am_mul Q e o U W V ∧
      Within Q e o V Y ∧ AbcParcelCover Q e o s Z W K := by
  have he := count_one w
  have ht := tally_output w (length_weight w) len
  rcases hs_row_cases w t o with to'|nt
  · obtain ⟨a,ha,ae⟩ := (rc_cases hY).resolve_left nY
    have se := (length_zero w).mp (tally_move w len am_refl to')
    have hd := rc_succ he two
    exact ⟨e,e,e,he,am_one_left,am_one_left,⟨a,ha,an_swap w ae⟩,
      abc_parcel_unit w (abc_power_count w hd dn)
        (abc_power_live w hd (roc_live w he two) dn) he (am_one_live w) (.inl se)⟩
  have hi := count_add w ht ht tt
  have hH := count_add w hi ht it
  have nh := abc_add_live w ht hi nt (an_swap w it)
  obtain ⟨z,Yz⟩ := (an_group w).reversible.toProbeSum.total Y e
  obtain ⟨E,hE,⟨a,_,na,ea⟩,B,V,b,hB,BE,Bh,Eh,Vz,zb⟩ :=
    abc_radix_exists w hH nh (rc_succ hY Yz) ⟨Y,hY,nY,an_swap w Yz⟩
  have nB : ¬ SameRow Q B o := fun bo =>
    na (am_trans (rc_injective w (an_swap w ea) BE am_refl) bo)
  obtain ⟨W,Bt,hW,_⟩ := abc_power w hB nB ht
  obtain ⟨U,hU,WW⟩ := cd_mul w hW hW
  have UW := (rpow_add_iff w (rpow_add w Bt Bt tt WW) Bt it).mp Bh
  have hb := abc_power_count w hE Eh
  obtain ⟨H,_,bb⟩ := cd_mul w hb hb
  have Yb := within_trans w (show Within Q e o Y z from ⟨e,he,Yz⟩) zb
  have ZH := abc_mul_mono w hY hb Yb Yb YY bb
  obtain ⟨S,codes,cover⟩ := abc_parcel_tree w two hB nB BE hs ns len tm Bt
    (rpow_add w Eh Eh hh bb) dn
  exact ⟨W,U,V,hW,WW,UW,abc_radix_previous w Yz Vz,S,codes,
    fun x hit xZ => cover x hit (within_trans w xZ ZH)⟩

#print axioms abc_parcel_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
