import OPQuintSingle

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

/-- Compare the correction after removing one copy of five.
    Away from the exact base, division preserves a free return. -/
theorem op_quint_finish {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r p)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s a) (gg : IntrinsicSum Q g g a)
    (tx : am_mul Q e o F x m) (hz : CountPrime Q e o z) (oz : ¬ CountDvd Q e o d z)
    (full : rpow_at Q e o z l u) (read : DivisorRead Q e o u i b) (br : SameRow Q b r)
    (hh : rc_count Q e o h) (uh : am_mul Q e o u h m)
    (back : OPFreePeriod Q e o r p h)
    (off : (¬ SameRow Q z F) → CountDvd Q e o F h ∧ OPFreePeriod Q e o r p F) : False := by
  have ht := op_five_prime w two three four five
  rcases hs_row_cases w z F with zt|diff
  · exact op_quint_single w two three four five hr rr hg rg eg hs se rs gg
      (fun df => oz (cd_move w df am_refl (am_rev zt))) (rpow_move w full zt am_refl am_refl)
      read br hh uh tx back
  obtain ⟨⟨j,hj,tj⟩,ft⟩ := off diff
  obtain ⟨v,_,uj⟩ := cd_mul w (op_period_power_count w hz.1 full) hj
  have ju := aq_comm w uj (cd_axis w hj)
  have tv := op_reassociate w tj ju (aq_comm w uh (cd_axis w hh))
  have vx := (am_cancel w ht.2.1 tv tx).mpr am_refl
  exact op_weight_miss w two hr rr hg rg eg hs se rs gg hz oz
    ⟨d,rc_succ (count_one w) two,az_rotate w three two four⟩ full read br hj
    (am_move w uj am_refl am_refl vx) (op_mixed_free_div w hr (count_mul w hr.1 hr.1 rr)
      (aq_live w rr hr.2.1 hr.2.1) hj tj ft back)

#print axioms op_quint_finish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
