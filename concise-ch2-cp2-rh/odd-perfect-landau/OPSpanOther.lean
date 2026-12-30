import OPSpanPrice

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

/-- If a full power divides the product of the two quotients,
    it must divide a single quotient. The other then divides
    the residual factor u. -/
theorem op_span_other {S T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hS : CountPrime Q e o S)
    (hp : CountPrime Q e o p) (pj : rpow_at Q e o p j y)
    (half : DivisorRead Q e o y c v) (je : IntrinsicSum Q j e n)
    (py : am_mul Q e o p y x) (xe : IntrinsicSum Q x e z)
    (hi : rc_count Q e o i) (si : am_mul Q e o S i v)
    (ht : rc_count Q e o T) (dt : am_mul Q e o d T z)
    (it : am_mul Q e o i T a) (hq : CountPrime Q e o q) (qd : ¬ CountDvd Q e o q d)
    (power : rpow_at Q e o q k g) (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (gu : am_mul Q e o g u a) : Within Q e o i u := by
  have ga : CountDvd Q e o g a := ⟨u,hu,gu⟩
  have ng := op_pow_live w hq.2.1 power
  rcases cd_decide w hq.1 hi with qi|miss
  · have qv := cd_trans w qi ⟨S,hS.1,aq_comm w si (cd_axis w hi)⟩
    have back := (op_power_hit w hp hq pj half py je).1.mpr (.inr qv)
    have zd := residue_add_right w hq.1 hq.2.1 back (count_one w) xe two
    have qt : ¬ CountDvd Q e o q T := fun qt => qd (residue_dvd_transport w hq.1 zd
      (cd_trans w qt ⟨d,rc_succ (count_one w) two,aq_comm w dt (cd_axis w ht)⟩))
    obtain ⟨b,hb,gb⟩ := op_power_cancel w hq power ht hi qt (aq_comm w it (cd_axis w ht)) ga
    obtain ⟨r,_,bt⟩ := cd_mul w hb ht
    have ru := (am_cancel w ng (op_reassociate w gb bt it) gu).mpr am_refl
    have tu := divisor_within w ht nu ⟨b,hb,am_move w (aq_comm w bt (cd_axis w ht)) am_refl am_refl ru⟩
    exact within_trans w (op_span_price w two hS hp pj half py xe hi si ht dt) tu
  obtain ⟨b,hb,gb⟩ := op_power_cancel w hq power hi ht miss it ga
  obtain ⟨r,_,bi⟩ := cd_mul w hb hi
  have ru := (am_cancel w ng (op_reassociate w gb bi (aq_comm w it (cd_axis w ht))) gu).mpr am_refl
  exact divisor_within w hi nu ⟨b,hb,am_move w (aq_comm w bi (cd_axis w hi)) am_refl am_refl ru⟩

#print axioms op_span_other
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
