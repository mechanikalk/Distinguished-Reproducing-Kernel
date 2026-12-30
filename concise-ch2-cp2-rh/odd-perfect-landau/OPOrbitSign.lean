import OPOrbitSignLock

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


/-- When L=ux+c and h=q−1, the donor reading gives h r^x ≡ −1
    modulo Y. Multiplying r^L + g by h^u leaves the comparison
    of r^c with g h^u up to sign, at the same full power Y. -/
theorem op_orbit_sign {A P' Y L C H T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (hg : rc_count Q e o g) (dg : IntrinsicSum Q d g r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A i P')
    (pe : IntrinsicSum Q P' e n) (zz : IntrinsicSum Q z z n)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j Y)
    (scan : DivisorRead Q e o Y l b) (rx : rpow_at Q e o r x b)
    (yz : CountDvd Q e o Y z) (ke : IntrinsicSum Q k e L)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q)
    (ux : am_mul Q e o u x v) (lc : IntrinsicSum Q v c L)
    (pc : rpow_at Q e o r c C) (hu : rpow_at Q e o h u H)
    (gh : am_mul Q e o g H T) :
    CongruentCount Q e o Y C T ∨ ∃ s, IntrinsicSum Q C T s ∧ CountDvd Q e o Y s := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨R,hR,ra⟩ := cd_mul w hr.1 (count_read_counts w first.2).1
  obtain ⟨m,rg,ym⟩ := op_orbit_sign_lock w two hr hg dg pow first pe zz yz ra
  have hY := (count_read_counts w scan.2).1
  have hb := op_period_power_count w hr.1 rx
  obtain ⟨Z,hZ,hb'⟩ := cd_mul w hh hb
  obtain ⟨Q',_,qy⟩ := cd_mul w hq.1 hY
  have ze := op_geometric w hq full scan he qy hb'
  have yq : CountDvd Q e o Y Q' := ⟨q,hq.1,aq_comm w qy (cd_axis w hY)⟩
  obtain ⟨B,_,bu,_⟩ := rpow_total w (cd_axis w hb) (rpow_count hu)
  have hB := op_period_power_count w hb bu
  have hH := op_period_power_count w hh hu
  obtain ⟨U,hU,bH⟩ := cd_mul w hB hH
  obtain ⟨U',_,zu⟩ := cd_mul w hZ hU
  have sign := op_cap_return_sign w hY scan.1 hZ ze yq
    ((rpow_product w (aq_comm w hb' (cd_axis w hb)) bu hu).mpr bH) zu
  have rv := op_iterated_power w rx bu (aq_comm w ux (cd_axis w (rpow_count rx)))
  have cb := (rpow_add_iff w pc rv (an_swap w lc)).mp (rpow_succ pow ke ra)
  obtain ⟨W,hW,rh⟩ := cd_mul w hR hH
  have cu := op_reassociate w cb bH rh
  obtain ⟨S,_,mh⟩ := cd_mul w (count_add w hR hg rg) hH
  have wt := ad_right w (an_group w) rg rh gh mh
  have ys : CountDvd Q e o Y S := cd_trans w ym ⟨H,hH,mh⟩
  have hC := op_period_power_count w hr.1 pc
  have hT := count_mul w hg hH gh
  have scale := op_cap_return_scale w hY scan.1 hC hU cu (residue_refl w hW hY scan.1)
  rcases sign with ⟨pos,_⟩|⟨neg,_⟩
  · obtain ⟨s,ct⟩ := plus C T
    have ss := residue_add_right w hY scan.1 (scale.1 pos) hT ct wt
    exact .inr ⟨s,ct,residue_dvd_transport w hY (residue_symm ss) ys⟩
  obtain ⟨s,cw,a,ha,ya⟩ := scale.2 neg
  obtain ⟨a',ha',ya'⟩ := ys
  obtain ⟨t,st⟩ := plus s T
  exact .inl (residue_trans w hY
    (residue_add_multiple w hC hY scan.1 ha' ya' (az_rotate w cw wt st))
    (residue_symm (residue_add_multiple w hT hY scan.1 ha ya (an_swap w st))))

#print axioms op_orbit_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
