import OPOrbitTail

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Write the sum at Y as gB, with B = r^x, and take a = g(q−1).
    Then aB + 1 = qY. When L = ux+c, multiplying the return
    r^L + G by H = a^u compares r^c and GH up to sign at any
    positive common divisor of Y and the half reading z. -/
theorem op_mixed_sign {A P' Y B L C H T G : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (hG : rc_count Q e o G) (dG : IntrinsicSum Q d G r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A i P')
    (pe : IntrinsicSum Q P' e n) (zz : IntrinsicSum Q z z n)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j Y)
    (scan : DivisorRead Q e o Y l b) (rx : rpow_at Q e o r x B)
    (hg : rc_count Q e o g) (gb : am_mul Q e o g B b)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (my : CountDvd Q e o m Y) (mz : CountDvd Q e o m z) (ke : IntrinsicSum Q k e L)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q) (ga : am_mul Q e o g h a)
    (ux : am_mul Q e o u x v) (lc : IntrinsicSum Q v c L)
    (pc : rpow_at Q e o r c C) (hu : rpow_at Q e o a u H)
    (gh : am_mul Q e o G H T) :
    CongruentCount Q e o m C T ∨ ∃ s, IntrinsicSum Q C T s ∧ CountDvd Q e o m s := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨R,hR,ra⟩ := cd_mul w hr.1 (count_read_counts w first.2).1
  obtain ⟨D',rg,md⟩ := op_orbit_sign_lock w two hr hG dG pow first pe zz mz ra
  have hY := (count_read_counts w scan.2).1
  have hB := op_period_power_count w hr.1 rx
  have ha := count_mul w hg hh ga
  obtain ⟨Z,hZ,ab⟩ := cd_mul w ha hB
  obtain ⟨Q',_,qy⟩ := cd_mul w hq.1 hY
  have hb := op_reassociate w (aq_comm w ga (cd_axis w hh)) gb ab
  have ze := op_geometric w hq full scan he qy hb
  have yq : CountDvd Q e o Y Q' := ⟨q,hq.1,aq_comm w qy (cd_axis w hY)⟩
  obtain ⟨V,_,bu,_⟩ := rpow_total w (cd_axis w hB) (rpow_count hu)
  have hV := op_period_power_count w hB bu
  have hH := op_period_power_count w ha hu
  obtain ⟨U,hU,vH⟩ := cd_mul w hV hH
  obtain ⟨U',_,zu⟩ := cd_mul w hZ hU
  have sign := op_cap_return_sign w hm nm hZ ze (cd_trans w my yq)
    ((rpow_product w (aq_comm w ab (cd_axis w hB)) bu hu).mpr vH) zu
  have rv := op_iterated_power w rx bu (aq_comm w ux (cd_axis w (rpow_count rx)))
  have cv := (rpow_add_iff w pc rv (an_swap w lc)).mp (rpow_succ pow ke ra)
  obtain ⟨W,hW,rh⟩ := cd_mul w hR hH
  have cu := op_reassociate w cv vH rh
  obtain ⟨S,_,mh⟩ := cd_mul w (count_add w hR hG rg) hH
  have wt := ad_right w (an_group w) rg rh gh mh
  have ms : CountDvd Q e o m S := cd_trans w md ⟨H,hH,mh⟩
  have hC := op_period_power_count w hr.1 pc
  have hT := count_mul w hG hH gh
  have scale := op_cap_return_scale w hm nm hC hU cu (residue_refl w hW hm nm)
  rcases sign with ⟨pos,_⟩|⟨neg,_⟩
  · obtain ⟨s,ct⟩ := plus C T
    have ss := residue_add_right w hm nm (scale.1 pos) hT ct wt
    exact .inr ⟨s,ct,residue_dvd_transport w hm (residue_symm ss) ms⟩
  obtain ⟨s,cw,t,ht,mt⟩ := scale.2 neg
  obtain ⟨t',ht',mt'⟩ := ms
  obtain ⟨p,st⟩ := plus s T
  exact .inl (residue_trans w hm
    (residue_add_multiple w hC hm nm ht' mt' (az_rotate w cw wt st))
    (residue_symm (residue_add_multiple w hT hm nm ht mt (an_swap w st))))

#print axioms op_mixed_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
