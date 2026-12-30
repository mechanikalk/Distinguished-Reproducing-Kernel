import BExSlices

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h k l p q r t : X} {R U : X → X → Prop}

/-- At the selected endpoint the positive difference v of the two
    signed totals itself satisfies v^k > c i^b. -/
def BExGap (Q : X → X → Prop) (e o : X) (R U : X → X → Prop) (r a c k b : X) : Prop :=
  ∃ i x y z v u p q, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ Smaller Q e o r i ∧
    BOTotal Q e o R i x ∧ BOTotal Q e o U i y ∧ am_mul Q e o a x z ∧
    IntrinsicSum Q y v z ∧ rc_count Q e o v ∧ ¬ SameRow Q v o ∧
    rpow_at Q e o v k u ∧ rpow_at Q e o i b p ∧ am_mul Q e o c p q ∧ Smaller Q e o q u

/-- If both i and the difference are at most m, then four times
    their sum is at most eight times m. Testing first m = i forces
    a positive difference larger than i. Testing that difference
    next removes both the linear contribution and the multiplier. -/
theorem bex_power (w : rw_marked Q e o f M D P)
    (left : BOData Q e o R) (right : BOData Q e o U) (ha : Whole Q e o a)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q)
    (eight : IntrinsicSum Q q q t) (hl : rc_count Q e o l)
    (lk : IntrinsicSum Q l e k) (sum : IntrinsicSum Q l k b)
    (tk : rpow_at Q e o t k h) (hc : rc_count Q e o c)
    (cd : IntrinsicSum Q c e d) (hd : am_mul Q e o h d g)
    (hit : BExRise Q e o R U r a g k b) :
    BExGap Q e o R U r a c k b := by
  obtain ⟨i,x,y,z,v,u,P',Q',hi,ni,ri,ix,iy,ax,⟨w',A,B,iz,yA,AA,BB⟩,
    hv,_,vk,ib,gP,large⟩ := hit
  have grp := an_group w
  obtain ⟨s,ys⟩ := grp.reversible.onto y z
  have hx := bo_signed w (bo_sum_data w left) ix
  have hy := bo_signed w (bo_sum_data w right) iy
  have signed := bpo_diff w (whole_mul w ha hx ax) hy (an_swap w ys)
  obtain ⟨m,is'⟩ := grp.reversible.toProbeSum.total i s
  have mA := grp.cancel (az_rotate w ys (an_swap w is') (an_swap w iz)) yA am_refl
  have isA := (ag_rows w am_refl am_refl mA).mp is'
  have hp := rc_succ (count_one w) two
  have hq := count_add w hp hp four
  have ht := count_add w hq hq eight
  have hh := bmo_count w ht tk
  have hk := rc_succ hl lk
  have hP := bmo_count w hi ib
  obtain ⟨D',_,dP⟩ := cd_mul w (rc_succ hc cd) hP
  have stop : ∀ n N, rc_count Q e o n → rpow_at Q e o n k N →
      Within Q e o i n → Within Q e o s n → Within Q e o N D' → False := by
    intro n N hn nk inn sn low
    obtain ⟨X',_,pn⟩ := cd_mul w hp hn
    obtain ⟨Y,_,qn⟩ := cd_mul w hq hn
    obtain ⟨Z,hZ,tn⟩ := cd_mul w ht hn
    have AX := bds_harmonic_add w inn sn isA ((ri_double w two).mp pn)
    have BY := bds_harmonic_add w AX AX AA (ad_right w grp four pn pn qn)
    have vZ := bds_harmonic_add w BY BY BB (ad_right w grp eight qn qn tn)
    obtain ⟨T,_,hN⟩ := cd_mul w hh (bmo_count w hn nk)
    have Zk := (rpow_product w tn tk nk).mpr hN
    exact read_no_back w large (within_trans w (bmo_mono w hv hZ vZ vk Zk)
      (be_mono w hh low hN (bhc_assoc w hd dP gP)))
  obtain ⟨L,il,hL⟩ := bmo_pow w hi hl
  obtain ⟨I,ik,hI⟩ := bmo_pow w hi hk
  have IP := be_mono w hI (be_pos w hL (bmo_live w ni il)) (am_one_right w (cd_axis w hI))
    (aq_comm w ((rpow_add_iff w il ik sum).mp ib) (cd_axis w hI))
  have PD := be_mono w hP (show Within Q e o e d from ⟨c,hc,an_swap w cd⟩)
    (am_one_right w (cd_axis w hP)) (aq_comm w dP (cd_axis w hP))
  obtain ⟨u',hu,nu,iu⟩ := (bds_bound w signed hi).resolve_right
    (fun si => stop i I hi ik (bo_inside w) si (within_trans w IP PD))
  have hs := count_add w hi hu iu
  have ns := (ro_rise w (roc_nonnegative w hi) ⟨roc_nonnegative w hu,nu⟩ iu).2
  obtain ⟨S,sk,hS⟩ := bmo_pow w hs hk
  obtain ⟨C,hC,cP⟩ := cd_mul w hc hP
  refine ⟨i,x,y,z,s,S,P',C,hi,ni,ri,ix,iy,ax,ys,hs,ns,sk,ib,cP,?_⟩
  exact (bds_bound w (.inl hS) hC).resolve_right (fun SC =>
    stop s S hs sk ⟨u',hu,iu⟩ (bo_inside w)
      (within_trans w SC ⟨P',hP,ad_right w grp cd cP am_one_left dP⟩))

#print axioms BExGap
#print axioms bex_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
