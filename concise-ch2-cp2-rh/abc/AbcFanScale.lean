import AbcFanLift
import AbcFanSplit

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

variable {A F L R : X}

/-- Reverse association without changing the name of the product. -/
theorem abc_fan_assoc (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b x) (bc : am_mul Q e o b c y) (xc : am_mul Q e o x c z) :
    am_mul Q e o a y z := by
  obtain ⟨t,ay,_⟩ := am_total w (ad_axis w ab) y
  exact am_move w ay am_refl am_refl (am_rev (am_assoc w ab bc xc ay))

/-- For q = 2p, the two halves use step L = 2l = p(4r).
    They have the same final modulus m = pL = ql. -/
theorem abc_fan_scale (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d F)
    (hp : rc_count Q e o p) (dp : am_mul Q e o d p q)
    (qr : am_mul Q e o q r l) (ql : am_mul Q e o q l m)
    (Fr : am_mul Q e o F r R) (ll : IntrinsicSum Q l l L) :
    am_mul Q e o p R L ∧ am_mul Q e o p L m := by
  have hd := rc_succ (count_one w) two
  have dL := (ri_double w two).mpr ll
  obtain ⟨z,dq,_⟩ := am_total w (cd_axis w hd) q
  have Fp := am_compose w four dp dq
  have zr := am_compose w dq qr dL
  exact ⟨abc_fan_assoc w (aq_comm w Fp (cd_axis w hp)) Fr zr,
    abc_fan_assoc w (aq_comm w dp (cd_axis w hp)) dL ql⟩

/-- If a = r s with s odd, the new first summand 4ab has
    the form (4r)(sb). Both possible second factors are odd. -/
theorem abc_fan_factor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d F)
    (hs : rc_count Q e o s) (os : ¬ CountDvd Q e o d s)
    (rs : am_mul Q e o r s a) (Fr : am_mul Q e o F r R)
    (hb : rc_count Q e o b) (ob : ¬ CountDvd Q e o d b)
    (ab : am_mul Q e o a b x) (dx : am_mul Q e o d x y) (dy : am_mul Q e o d y A) :
    ∃ t, rc_count Q e o t ∧ (¬ CountDvd Q e o d t) ∧ am_mul Q e o R t A := by
  obtain ⟨t,ht,sb⟩ := cd_mul w hs hb
  have rt := abc_fan_assoc w rs sb ab
  exact ⟨t,ht,fun hit => (count_euclid w (abc_leg_two_prime w two) hs hb sb hit).elim os ob,
    am_compose w Fr rt (am_compose w four dx dy)⟩

/-- One common rule for both transitions of the comparison index. -/
theorem abc_fan_next (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (lk : IntrinsicSum Q l k j) (ll : IntrinsicSum Q l l i) :
    IntrinsicSum Q j e i :=
  an_swap w (az_rotate w (an_swap w kl) (an_swap w lk) ll)

#print axioms abc_fan_assoc
#print axioms abc_fan_scale
#print axioms abc_fan_factor
#print axioms abc_fan_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
