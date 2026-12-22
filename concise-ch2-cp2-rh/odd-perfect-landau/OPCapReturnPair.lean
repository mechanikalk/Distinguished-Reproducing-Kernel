import OPCapReturnScale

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

/-- Write L=ux+c and c+d=x. For G=g(q−1) the donor reading
    gives Z=G p^x with Z+1=qY. Both vC Z^u and v Z^(u+1)
    contain v p^L ≡ v. Their signs are opposite. -/
theorem op_cap_return_pair {A B L Y W X' G C T H H' : X}
    (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k A) (ke : IntrinsicSum Q k e L) (first : DivisorRead Q e o A i B)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j Y) (scan : DivisorRead Q e o Y l W)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q) (hg : rc_count Q e o g)
    (px : rpow_at Q e o p x X') (gx : am_mul Q e o g X' W) (gh : am_mul Q e o g h G)
    (hv : rc_count Q e o v) (vb : am_mul Q e o v B b) (div : CountDvd Q e o Y b)
    (ux : am_mul Q e o u x n) (lc : IntrinsicSum Q n c L) (cd : IntrinsicSum Q c d x)
    (pc : rpow_at Q e o p c C) (pd : rpow_at Q e o p d T) (gu : rpow_at Q e o G u H)
    (hg' : am_mul Q e o H G H') (hd : am_mul Q e o H' T t)
    (vc : am_mul Q e o v C a) (vh : am_mul Q e o v H r) (vt : am_mul Q e o v t s) :
    (CongruentCount Q e o Y a r ∧ (∃ z, IntrinsicSum Q s v z ∧ CountDvd Q e o Y z)) ∨
    ((∃ z, IntrinsicSum Q a r z ∧ CountDvd Q e o Y z) ∧ CongruentCount Q e o Y s v) := by
  have hY := (count_read_counts w scan.2).1
  have hG := count_mul w hg hh gh
  have hX := op_period_power_count w hp.1 px
  obtain ⟨Z,hZ,gz⟩ := cd_mul w hG hX
  obtain ⟨Q',_,qy⟩ := cd_mul w hq.1 hY
  have hw := op_reassociate w (aq_comm w gh (cd_axis w hh)) gx gz
  have ze := op_geometric w hq full scan he qy hw
  have yq : CountDvd Q e o Y Q' := ⟨q,hq.1,aq_comm w qy (cd_axis w hY)⟩
  obtain ⟨R,_,xu,_⟩ := rpow_total w (cd_axis w hX) (rpow_count gu)
  have hR := op_period_power_count w hX xu
  have hH := op_period_power_count w hG gu
  obtain ⟨U,hU,hr⟩ := cd_mul w hH hR
  obtain ⟨U',hU',zu⟩ := cd_mul w hZ hU
  have sign := op_cap_return_sign w hY scan.1 hZ ze yq ((rpow_product w gz gu xu).mpr hr) zu
  obtain ⟨P',hP,pa⟩ := cd_mul w hp.1 (count_read_counts w first.2).1
  obtain ⟨V,hV,vp⟩ := cd_mul w hv hP
  have back := op_cap_return_lock w hY scan.1 hp pow first pa hv vb div vp
  have pn := op_iterated_power w px xu (aq_comm w ux (cd_axis w (rpow_count px)))
  have cr := (rpow_add_iff w pc pn (an_swap w lc)).mp (rpow_succ pow ke pa)
  have hC := op_period_power_count w hp.1 pc
  obtain ⟨m,_,ph⟩ := cd_mul w hP hH
  obtain ⟨b',_,vH⟩ := cd_mul w hV hH
  have rp := am_compose w vh (aq_comm w ph (cd_axis w hH)) (op_reassociate w vp ph vH)
  have au := aq_quad w vh cr vc hr rp
  have left := op_cap_return_scale w hY scan.1 (count_mul w hv hC vc) hU au
    (residue_mul_right w hY scan.1 back hH vH vh)
  have hT := op_period_power_count w hp.1 pd
  have ht := count_mul w (count_mul w hH hG hg') hT hd
  obtain ⟨j',_,xr⟩ := cd_mul w hX hR
  have tc := (rpow_add_iff w pd pc (an_swap w cd)).mp px
  have tp := op_reassociate w tc cr xr
  have hp' := aq_quad w gz hr (aq_comm w hg' (cd_axis w hG)) xr zu
  have tP := am_compose w hd tp hp'
  obtain ⟨l',_,vT⟩ := cd_mul w hV ht
  have vu := op_reassociate w vp (aq_comm w tP (cd_axis w hP)) vT
  have right := op_cap_return_scale w hY scan.1 hv hU' vu
    (residue_mul_right w hY scan.1 back ht vT vt)
  rcases sign with ⟨pos,neg⟩|⟨neg,pos⟩
  · obtain ⟨z,vs,yz⟩ := right.2 neg
    exact .inl ⟨left.1 pos,z,an_swap w vs,yz⟩
  exact .inr ⟨left.2 neg,residue_symm (right.1 pos)⟩

#print axioms op_cap_return_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
