import SignedSkew

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Equality of two rows is decidable by testing their difference at
    the origin. The disjunction is local to the marked relation. -/
theorem hs_row_cases (w : rw_marked Q e o f M D P) (a b : X) :
    SameRow Q a b ∨ ¬ SameRow Q a b := by
  have g := an_group w
  obtain ⟨x,bx⟩ := g.reversible.onto b a
  have bo := (g.reversible.toProbeSum.zero g.origin b).2
  rcases ro_cases w x with xo|nx
  · exact .inl (g.single ((ag_rows w am_refl xo am_refl).mp bx) bo)
  exact .inr (fun h => nx (g.cancel bx bo h))

/-- If k and l have squares separated by the same difference as k and
    l themselves, their difference vanishes unless k + l is the unit. -/
theorem hs_square_gap (w : rw_marked Q e o f M D P)
    (kk : am_mul Q e o k k q) (ll : am_mul Q e o l l r)
    (lp : IntrinsicSum Q l p k) (rp : IntrinsicSum Q r p q)
    (sum : IntrinsicSum Q l k t) (ne : ¬ SameRow Q e t) : SameRow Q p o := by
  have g := an_group w
  have rk := ad_axis w kk
  have rl := ad_axis w ll
  have rt := an_sum_axis w rl rk sum
  have rp' := az_diff_axis w rl rk lp
  obtain ⟨_,lk,_⟩ := am_total w rl k
  obtain ⟨_,li,_⟩ := am_total w rl p
  obtain ⟨_,kj,_⟩ := am_total w rk p
  obtain ⟨_,tv,_⟩ := am_total w rt p
  have mid := ag_distrib w lp ll li lk
  have last := ag_distrib w lp (aq_comm w lk rk) kj kk
  have eq := g.cancel rp (az_rotate w mid (ad_right w g sum li kj tv) last) am_refl
  exact (ro_cases w p).resolve_right (fun np =>
    ne ((am_cancel w np (am_one_right w rp') (aq_comm w tv rp')).mpr eq))

/-- The factors on opposite faces sum to 2. If both pairs satisfy the
    nontrivial cubic collision equation, the two opposite factors agree. -/
theorem hs_opposite_factors (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (cu : IntrinsicSum Q c u t) (dv : IntrinsicSum Q d v t)
    (cd : am_mul Q e o c d q) (uv : am_mul Q e o u v r)
    (sum : IntrinsicSum Q c d k) (other : IntrinsicSum Q u v l)
    (kk : am_mul Q e o k k q) (ll : am_mul Q e o l l r)
    (rd : Aligned Q e d) (rv : Aligned Q e v) : SameRow Q c v := by
  have g := an_group w
  have rt := an_sum_axis w am_unit am_unit two
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨x,vx⟩ := g.reversible.onto v c
  have ux := az_difference w cu (an_swap w dv) vx
  obtain ⟨p,tx,_⟩ := am_total w rt x
  have xx := ad_right w g two am_one_left am_one_left tx
  have lp := raq_medial w ux vx other xx (an_swap w sum)
  obtain ⟨_,vx',_⟩ := am_total w rv x
  obtain ⟨_,dx,_⟩ := am_total w rd x
  obtain ⟨_,vd,_⟩ := am_total w rv d
  have mid := ag_distrib w ux (aq_comm w uv rv) vx' vd
  have last := ag_distrib w vx (aq_comm w vd rd) dx (aq_comm w cd rd)
  have rp := az_rotate w mid (ad_right w g (an_swap w dv) vx' dx tx) last
  obtain ⟨four,tt⟩ := g.reversible.toProbeSum.total t t
  have lk := raq_medial w (an_swap w cu) (an_swap w dv) other sum tt
  have et : ro_less Q e o e t := ⟨e,ro_unit w,two⟩
  have tf : ro_less Q e o t four := ⟨t,pt,tt⟩
  have po := hs_square_gap w kk ll lp rp lk (ro_strict w (ro_trans w et tf))
  have xo := ((am_zero w tx).mp po).resolve_left pt.2
  exact g.single ((ag_rows w am_refl xo am_refl).mp vx) (g.reversible.toProbeSum.zero g.origin v).2

/-- Compare both shifted cubes. A nonidentical pair must be opposite. -/
theorem hs_joint_opposite (w : rw_marked Q e o f M D P)
    (ai : IntrinsicSum Q a i o) (bj : IntrinsicSum Q b j o)
    (ar : ac_shift Q e o a r) (br : ac_shift Q e o b r)
    (is' : ac_shift Q e o i s) (js : ac_shift Q e o j s)
    (ne : ¬ SameRow Q a b) : IntrinsicSum Q a b o := by
  obtain ⟨c,_,ec,cc,cr⟩ := ar
  obtain ⟨d,_,ed,dd,dr⟩ := br
  obtain ⟨u,_,eu,uu,us⟩ := is'
  obtain ⟨v,_,ev,vv,vs⟩ := js
  have g := an_group w
  have nij : ¬ SameRow Q i j := fun h => ne (an_unique w
    (an_swap w ai) (an_swap w ((ag_rows w am_refl (am_rev h) am_refl).mp bj)))
  obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
  have to' := (g.reversible.toProbeSum.zero g.origin t).2
  have cu := raq_medial w two ai ec eu to'
  have dv := raq_medial w two bj ed ev to'
  obtain ⟨k,sum⟩ := g.reversible.toProbeSum.total c d
  obtain ⟨l,other⟩ := g.reversible.toProbeSum.total u v
  obtain ⟨_,cd,_⟩ := am_total w (ad_axis w cc) d
  obtain ⟨_,uv,_⟩ := am_total w (ad_axis w uu) v
  have kk := hs_equal_cubes w ⟨_,cc,cr⟩ ⟨_,dd,dr⟩ (fun h => ne (g.cancel ec ed h)) am_refl sum cd
  have ll := hs_equal_cubes w ⟨_,uu,us⟩ ⟨_,vv,vs⟩ (fun h => nij (g.cancel eu ev h)) am_refl other uv
  have cv := hs_opposite_factors w two cu dv cd uv sum other kk ll (ad_axis w dd) (ad_axis w vv)
  exact an_swap w ((ag_rows w am_refl (am_rev (g.cancel ec ev cv)) am_refl).mp bj)

/-- At a collision between opposites, (1+a)(1+b) is both 4 and 1+ab. -/
theorem hs_trapped_product (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n)
    (ra : Aligned Q e a) (ab : IntrinsicSum Q a b o) (ne : ¬ SameRow Q a b)
    (ar : ac_shift Q e o a r) (br : ac_shift Q e o b r) : am_mul Q e o a b n := by
  obtain ⟨c,_,ec,cc,cr⟩ := ar
  obtain ⟨d,_,ed,dd,dr⟩ := br
  have g := an_group w
  have sum := raq_medial w two ab ec ed (g.reversible.toProbeSum.zero g.origin t).2
  obtain ⟨p,ap,_⟩ := am_total w ra b
  obtain ⟨_,au,_⟩ := am_total w ra d
  obtain ⟨_,cd,_⟩ := am_total w (ad_axis w cc) d
  have tt := hs_equal_cubes w ⟨_,cc,cr⟩ ⟨_,dd,dr⟩ (fun h => ne (g.cancel ec ed h)) am_refl sum cd
  have four := ad_right w g two am_one_left am_one_left tt
  have en := az_rotate w two (an_swap w three) four
  obtain ⟨z,ep⟩ := g.reversible.toProbeSum.total e p
  have du := ad_right w g ec am_one_left au cd
  have pu := an_swap w (ag_distrib w ed (am_one_right w ra) ap au)
  have zo := raq_medial w ed pu ep (an_swap w ab) du
  have eq := g.single (g.reversible.toProbeSum.zero g.origin z).2 zo
  exact am_move w ap am_refl am_refl (g.cancel ep en eq)

/-- This is the complete exceptional case needed for cancellation. -/
theorem hs_shift_ambiguity (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n) (ra : Aligned Q e a)
    (ai : IntrinsicSum Q a i o) (bj : IntrinsicSum Q b j o)
    (ar : ac_shift Q e o a r) (br : ac_shift Q e o b r)
    (is' : ac_shift Q e o i s) (js : ac_shift Q e o j s) :
    SameRow Q a b ∨ (IntrinsicSum Q a b o ∧ am_mul Q e o a b n) := by
  rcases hs_row_cases w a b with h|ne
  · exact .inl h
  have ab := hs_joint_opposite w ai bj ar br is' js ne
  exact .inr ⟨ab,hs_trapped_product w two three ra ab ne ar br⟩

#print axioms hs_row_cases
#print axioms hs_square_gap
#print axioms hs_opposite_factors
#print axioms hs_joint_opposite
#print axioms hs_trapped_product
#print axioms hs_shift_ambiguity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
