import BMcGain1

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- For p ≥ 2(d + 3), the two entries supplying j ≥ p + (p − d)
    give p (p³)² ≤ (p − 1) ((p − 1)(p² + j))². -/
theorem bmc_gain (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rp : IntrinsicSum Q r e p)
    (hd : rc_count Q e o d) (hc : rc_count Q e o c) (cd : IntrinsicSum Q c d p)
    (pc : IntrinsicSum Q p c z) (hj : rc_count Q e o j) (zj : Within Q e o z j)
    (pp : am_mul Q e o p p q) (qj : IntrinsicSum Q q j k)
    (d1 : IntrinsicSum Q d e a) (d2 : IntrinsicSum Q a e b) (d3 : IntrinsicSum Q b e l)
    (ll : IntrinsicSum Q l l n) (np : Within Q e o n p)
    (rk : am_mul Q e o r k u) (pq : am_mul Q e o p q v)
    (uu : am_mul Q e o u u x) (vv : am_mul Q e o v v y)
    (rx : am_mul Q e o r x m) (py : am_mul Q e o p y t) : Within Q e o t m := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hp := rc_succ hr rp
  have hq := count_mul w hp hp pp
  have hu := count_mul w hr (count_add w hq hj qj) rk
  have hv := count_mul w hp hq pq
  have hb := rc_succ (rc_succ hd d1) d2
  have hl := rc_succ hb d3
  -- Split p = l + L with l ≤ L. Then H = L + 1 and c = H + 2.
  obtain ⟨g,hg,ng⟩ := np
  obtain ⟨L,lg⟩ := plus l g
  have hL := count_add w hl hg lg
  have lL := az_rotate w ll lg ng
  obtain ⟨H,Le⟩ := plus L e
  have hH := rc_succ hL Le
  have bH := az_rotate w d3 (an_swap w Le) lL
  obtain ⟨C,He⟩ := plus H e
  have aC := az_rotate w d2 (an_swap w He) bH
  obtain ⟨I,Ce⟩ := plus C e
  have Ic := grp.cancel (az_rotate w d1 (an_swap w Ce) aC) (an_swap w cd) am_refl
  have Cc := (ag_rows w am_refl am_refl Ic).mp Ce
  -- From p C ≤ r c, obtain p² + W ≤ r j, where W = p H.
  obtain ⟨W,hW,pH⟩ := cd_mul w hp hH
  obtain ⟨P₁,_,pC⟩ := cd_mul w hp (rc_succ hH He)
  obtain ⟨R,_,rq⟩ := cd_mul w hr hq
  obtain ⟨S,_,rP⟩ := cd_mul w hr hp
  obtain ⟨T,_,rc⟩ := cd_mul w hr hc
  obtain ⟨U,_,rz⟩ := cd_mul w hr (count_add w hp hc pc)
  obtain ⟨V,_,rj⟩ := cd_mul w hr hj
  obtain ⟨N,SP⟩ := plus S P₁
  have PT := bmc_gain_step w rp Cc ⟨d,hd,cd⟩ pC rc
  have NU := bds_harmonic_add w (bo_inside w) PT SP (ag_distrib w pc rP rc rz)
  have NV := within_trans w NU (be_mono w hr zj rz rj)
  have Sp := ad_right w grp rp rP am_one_left pp
  have Wp := ag_distrib w He pH (am_one_right w (cd_axis w hp)) pC
  have qW := defect_assoc w Sp (an_swap w Wp) SP
  obtain ⟨F,vW⟩ := plus v W
  have RF := az_rotate w (ad_right w grp rp rq am_one_left pq) qW vW
  have Fu := bds_harmonic_add w (bo_inside w) NV RF (ag_distrib w qj rq rj rk)
  -- Both p l and p L are at most r H. Their sum is p².
  obtain ⟨A,_,pl⟩ := cd_mul w hp hl
  obtain ⟨B,_,pL⟩ := cd_mul w hp hL
  obtain ⟨D,hD,rH⟩ := cd_mul w hr hH
  have BD := bmc_gain_step w rp Le ⟨b,hb,an_swap w bH⟩ pL rH
  have AD := within_trans w (be_mono w hp ⟨g,hg,lg⟩ pl pL) BD
  obtain ⟨K,DD⟩ := plus D D
  have qK := bds_harmonic_add w AD BD (ag_distrib w lL pl pL pp) DD
  obtain ⟨E,_,pK⟩ := cd_mul w hp (count_add w hD hD DD)
  obtain ⟨Z,_,rW⟩ := cd_mul w hr hW
  have pD := packet_commute w rH pH rW
  exact bmc_gain_square w hr rp hu hv hW vW Fu rW (ag_distrib w DD pD pD pK)
    (be_mono w hp qK pq pK) uu vv rx py

#print axioms bmc_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
