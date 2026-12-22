import OPTriPair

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

/-- Remove the two copies of three. If they form the exact
    square themselves, nothing can supply the first correction.
    Otherwise the same square survives the removal. -/
theorem op_tri_finish {N R Z : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r p)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s a) (gg : IntrinsicSum Q g g a)
    (xe : CongruentCount Q e o r x e) (nx : ¬ CongruentCount Q e o p x e)
    (tt : am_mul Q e o t t N) (hv : rc_count Q e o v) (tv : am_mul Q e o N v R)
    (hZ : rc_count Q e o Z) (zv : am_mul Q e o Z v x) (fZ : OPFreePeriod Q e o r p Z)
    (hz : CountPrime Q e o z) (oz : ¬ CountDvd Q e o d z)
    (zz : am_mul Q e o z z y) (full : rpow_at Q e o z d y)
    (power : DivisorRead Q e o y i b) (br : SameRow Q b r)
    (hm : rc_count Q e o m) (ym : am_mul Q e o y m R)
    (back : OPFreePeriod Q e o r p m)
    (off : CountDvd Q e o t m → OPFreePeriod Q e o r p t) : False := by
  have ht := count_prime_three w two three
  have nt := aq_live w tt ht.2.1 ht.2.1
  have hp := count_mul w hr.1 hr.1 rr
  have np := aq_live w rr hr.2.1 hr.2.1
  rcases hs_row_cases w z t with zt|diff
  · have yn := am_congr w zz tt zt zt
    have mv := (am_cancel w nt (am_move w ym yn am_refl am_refl) tv).mpr am_refl
    have zm := am_move w zv am_refl (am_rev mv) am_refl
    exact nx (op_free_lift w hr rr (count_mul w hZ hv zv) xe (op_period_pair w hr hp np zm fZ back))
  have hy := count_mul w hz.1 hz.1 zz
  have miss := op_distinct_free w hz ht diff
  have no : ¬ CountDvd Q e o t y := fun ty =>
    (count_euclid w ht hz.1 hz.1 zz ty).elim miss miss
  obtain ⟨j,hj,nj⟩ := op_power_cancel w ht (rpow_succ (rpow_one w (cd_axis w ht.1)) two tt)
    hy hm no ym (show CountDvd Q e o N R from ⟨v,hv,tv⟩)
  have ft := off (cd_trans w ⟨t,ht.1,tt⟩ ⟨j,hj,nj⟩)
  have fj := op_mixed_free_div w hr hp np hj nj (op_period_pair w hr hp np tt ft ft) back
  obtain ⟨c,_,yj⟩ := cd_mul w hy hj
  have ny := op_reassociate w nj (aq_comm w yj (cd_axis w hj)) (aq_comm w ym (cd_axis w hm))
  have cv := (am_cancel w nt ny tv).mpr am_refl
  have yz := am_move w yj am_refl am_refl cv
  obtain ⟨l,hl,jz⟩ := cd_mul w hj hZ
  exact op_weight_miss w two hr rr hg rg eg hs se rs gg hz oz
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ full power br hl
    (op_reassociate w yz jz (aq_comm w zv (cd_axis w hv))) (op_period_pair w hr hp np jz fj fZ)

#print axioms op_tri_finish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
