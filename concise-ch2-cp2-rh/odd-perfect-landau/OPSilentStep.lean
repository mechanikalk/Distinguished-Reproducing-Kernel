import OPSilentJoin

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

/-- At k(2a+1) keep 2a+1 copies of a and gain ka doublings. -/
theorem op_silent_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hk : rc_count Q e o k)
    (ok : ¬ CountDvd Q e o d k) (dk : am_mul Q e o d k m)
    (fact : OPFact Q e o m f') (ha : OPSilent Q e o a) (af : CountDvd Q e o a f')
    (ka : am_mul Q e o k a i)
    (dd : IntrinsicSum Q a a j) (je : IntrinsicSum Q j e s)
    (ks : am_mul Q e o k s n) (dn : am_mul Q e o d n r)
    (first : rpow_at Q e o a s x) (second : rpow_at Q e o d i y)
    (mul : am_mul Q e o x y c) :
    ∃ g b, OPFact Q e o r g ∧ OPSilent Q e o b ∧ CountDvd Q e o b g ∧ Within Q e o c b := by
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  have hi := count_mul w hk ha.1 ka
  have oi : ¬ CountDvd Q e o d i :=
    fun hit => (count_euclid w pd hk ha.1 ka hit).elim ok (op_silent_odd w two ha)
  have ai : CountDvd Q e o a i := ⟨k,hk,aq_comm w ka (cd_axis w ha.1)⟩
  obtain ⟨z,hz,di⟩ := cd_mul w hd hi
  have mi := am_compose w dk ka di
  obtain ⟨h,_,pow,_⟩ := rpow_total w (cd_axis w hd) hk
  obtain ⟨p,_,aa,_⟩ := rpow_total w (cd_axis w ha.1) ha.1
  obtain ⟨y',_,hy,_⟩ := rpow_total w (rpow_axis w pow) ha.1
  have y'y := rpow_congr w (op_iterated_power w pow hy ka) second am_refl am_refl
  obtain ⟨u,v,b,left,right,uv,part⟩ :=
    op_silent_repeat w hd dk hk hz ha.1 (op_period_power_count w hd pow)
      (fun _ _ _ _ _ hb db bz left right uv =>
        op_silent_block w two three four hk dk hb db hi oi di bz left right uv ha
          (cd_trans w af (op_trail_dvd w left fact)) ai pow)
      ha.1 mi aa (rpow_move w hy am_refl am_refl y'y)
  exact op_silent_join w two hk dk ha fact af ka di dd je ks dn first second mul
    left right uv aa part

#print axioms op_silent_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
