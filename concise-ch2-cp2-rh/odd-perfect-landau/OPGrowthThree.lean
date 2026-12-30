import OPGrowthThreeFour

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

/-- A lower bound on the base gives a lower bound at every
    common exponent, including the zero exponent. -/
theorem op_growth_three_floor (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hp : rc_count Q e o p)
    (low : Within Q e o h p) (pow : rpow_at Q e o p k a) :
    rc_count Q e o a ∧ ∃ z, rc_count Q e o z ∧
      rpow_at Q e o h k z ∧ Within Q e o z a := by
  refine rpow_induct pow (fun i x => rc_count Q e o x ∧ ∃ z, rc_count Q e o z ∧
    rpow_at Q e o h i z ∧ Within Q e o z x) ?_ ?_
  · intro i x io xe
    have hx := count_move w (count_one w) (am_rev xe)
    exact ⟨hx,x,hx,rpow_null (cd_axis w hh) io xe,
      o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  rintro i j x y _ ⟨hx,z,hz,hpow,zx⟩ ij py
  obtain ⟨b,hb,hz'⟩ := cd_mul w hh hz
  obtain ⟨c,_,pz⟩ := cd_mul w hp hz
  exact ⟨count_mul w hp hx py,b,hb,rpow_succ hpow ij hz',
    op_target_bound w hz low hz' pz (op_within_mul w hp zx pz py)⟩

/-- At length j = k+1, the left side is 3^j times 2·3²·j².
    Replacing the latter factor by 4^k gives exactly 3·12^k. -/
theorem op_growth_three (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e m)
    (twelve : am_mul Q e o t l h) (hp : rc_count Q e o p) (low : Within Q e o h p)
    (pow : rpow_at Q e o p k a) (ke : IntrinsicSum Q k e j)
    (trip : rpow_at Q e o t j b) (tj : am_mul Q e o t j c)
    (cc : am_mul Q e o c c r) (br : am_mul Q e o b r s)
    (ss : IntrinsicSum Q s s z) (ta : am_mul Q e o t a u)
    (big : Within Q e o m k) : Smaller Q e o z u := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hj := rpow_count trip
  obtain ⟨ha,n,hn,pn,na⟩ :=
    op_growth_three_floor w (count_mul w ht hl twelve) hp low pow
  obtain ⟨x,_,px,_⟩ := rpow_total w (cd_axis w ht) (rpow_count pow)
  obtain ⟨y,_,py,_⟩ := rpow_total w (cd_axis w hl) (rpow_count pow)
  have xy := (rpow_product w twelve px py).mp pn
  have tx := (rpow_step w px ke).mp trip
  obtain ⟨v,_,tn⟩ := cd_mul w ht hn
  have by' := am_compose w tx xy tn
  have vu := op_within_mul w ht na tn ta
  obtain ⟨i,hi,tt⟩ := cd_mul w ht ht
  obtain ⟨g,_,di⟩ := cd_mul w hd hi
  obtain ⟨q,hq,jj⟩ := cd_mul w hj hj
  obtain ⟨a',_,iq⟩ := cd_mul w hi hq
  have ir := am_move w iq am_refl am_refl (am_congr w (aq_quad w tt jj tj tj iq) cc am_refl am_refl)
  have hc := count_mul w ht hj tj
  obtain ⟨f',rr⟩ := (an_group w).reversible.toProbeSum.total r r
  have gq := am_compose w di ir ((ri_double w two).mpr rr)
  have fy := op_growth_three_four w two three four five tt di py ke jj gq big
  have live : rc_count Q e o b ∧ ¬ SameRow Q b o := by
    refine rpow_induct trip (fun _ a => rc_count Q e o a ∧ ¬ SameRow Q a o) ?_ ?_
    · exact fun _ _ _ ae => ⟨count_move w one (am_rev ae),
        fun ao => am_one_live w (am_trans (am_rev ae) ao)⟩
    exact fun _ _ _ _ _ h _ prod =>
      ⟨count_mul w ht h.1 prod,aq_live w prod (roc_live w hd three) h.2⟩
  obtain ⟨b',bf,_⟩ := am_total w (cd_axis w live.1) f'
  have bz := am_move w bf am_refl am_refl ((an_group w).single (ag_distrib w rr br br bf) ss)
  have zv := op_growth_three_scale w live.1 live.2 fy bz by'
  have hs := count_mul w live.1 (count_mul w hc hc cc) br
  exact (op_bound w (count_mul w ht ha ta) (count_add w hs hs ss)).resolve_left
    (fun uz => read_no_back w zv (within_trans w vu uz))

#print axioms op_growth_three_floor
#print axioms op_growth_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
