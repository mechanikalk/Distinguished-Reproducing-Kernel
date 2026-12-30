import OPMixedOnlyRest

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

/-- Compute the correction on X itself. If the unique exact
    base is three, division removes one copy of it. Otherwise
    division removes a factor with a return modulo r². -/
theorem op_mixed_finish (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r p)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s a) (gg : IntrinsicSum Q g g a)
    (tx : am_mul Q e o t x m) (hz : CountPrime Q e o z) (oz : ¬ CountDvd Q e o d z)
    (zz : am_mul Q e o z z u) (read : DivisorRead Q e o u i b) (br : SameRow Q b r)
    (hh : rc_count Q e o h) (uh : am_mul Q e o u h m)
    (back : OPFreePeriod Q e o r p h)
    (off : (¬ SameRow Q z t) → CountDvd Q e o t h ∧ OPFreePeriod Q e o r p t) : False := by
  have ht := count_prime_three w two three
  rcases hs_row_cases w z t with zt|diff
  · have tt := am_move w zz zt zt am_refl
    obtain ⟨j,_,th⟩ := cd_mul w ht.1 hh
    have jx := (am_cancel w ht.2.1 (op_reassociate w tt th uh) tx).mpr am_refl
    exact op_mixed_single w two three hr rr hg rg eg hs se rs gg tt read br hh
      (am_move w th am_refl am_refl jx) back
  obtain ⟨⟨j,hj,tj⟩,ft⟩ := off diff
  obtain ⟨v,_,uj⟩ := cd_mul w (count_mul w hz.1 hz.1 zz) hj
  have ju := aq_comm w uj (cd_axis w hj)
  have tv := op_reassociate w tj ju (aq_comm w uh (cd_axis w hh))
  have vx := (am_cancel w ht.2.1 tv tx).mpr am_refl
  exact op_weight_miss w two hr rr hg rg eg hs se rs gg hz oz
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    (rpow_succ (rpow_one w (cd_axis w hz.1)) two zz) read br hj
    (am_move w uj am_refl am_refl vx) (op_mixed_free_div w hr (count_mul w hr.1 hr.1 rr)
      (aq_live w rr hr.2.1 hr.2.1) hj tj ft back)

#print axioms op_mixed_finish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
