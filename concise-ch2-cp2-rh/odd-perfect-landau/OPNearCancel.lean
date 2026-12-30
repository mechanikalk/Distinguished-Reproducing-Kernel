import OPCrowdFan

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

/-- A divisor of both an input and its norm divides the unit. -/
theorem op_near_unit (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x u) (ue : IntrinsicSum Q u e n)
    (hq : rc_count Q e o q) (qx : CountDvd Q e o q x) (qn : CountDvd Q e o q n) :
    SameRow Q q e := by
  obtain ⟨k,hk,qk⟩ := cd_diff w hq (count_one w) (cd_trans w qx ⟨x,hx,xx⟩) qn ue
  exact (factor_one w hq hk qk).1

/-- A divisor of the norm can cancel any factor of the input.
    Splitting the divisor across the product leaves a unit on that side. -/
theorem op_near_cancel (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x u) (ue : IntrinsicSum Q u e n)
    (hq : rc_count Q e o q) (qn : CountDvd Q e o q n)
    (hd : rc_count Q e o d) (dx : CountDvd Q e o d x) (ht : rc_count Q e o t)
    (dt : am_mul Q e o d t r) (qr : CountDvd Q e o q r) : CountDvd Q e o q t := by
  obtain ⟨a,b,ha,hb,ab,ad,bt⟩ := op_strip_factor w hq hd ht dt qr
  have ae := op_near_unit w hx xx ue ha (cd_trans w ad dx) (cd_trans w ⟨b,hb,ab⟩ qn)
  exact cd_move w bt (am_rev (am_congr w ab am_one_left ae am_refl)) am_refl

/-- If the gap divides the stride, a shared divisor of the two norms
    divides the sum of the indices. Cancel both copies of the stride
    and the gap from the difference of the squares. -/
theorem op_near_sum {F : X} (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (hq : rc_count Q e o q)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (fa : am_mul Q e o F a x) (xx : am_mul Q e o x x u)
    (ue : IntrinsicSum Q u e n) (qn : CountDvd Q e o q n)
    (fb : am_mul Q e o F b v) (vv : am_mul Q e o v v l)
    (le : IntrinsicSum Q l e m) (qm : CountDvd Q e o q m)
    (hi : rc_count Q e o i) (div : CountDvd Q e o i F)
    (gap : IntrinsicSum Q a i b ∨ IntrinsicSum Q b i a)
    (sum : IntrinsicSum Q a b s) : CountDvd Q e o q s := by
  have hx := count_mul w hF ha fa
  have hv := count_mul w hF hb fb
  have hs := count_add w ha hb sum
  obtain ⟨k,hk,fk⟩ := cd_mul w hF hi
  obtain ⟨t,ht,ft⟩ := cd_mul w hF hs
  obtain ⟨j,hj,ij⟩ := cd_mul w hi ht
  obtain ⟨r,hr,kr⟩ := cd_mul w hk ht
  have xv := ag_distrib w sum fa fb ft
  have qr : CountDvd Q e o q r := by
    rcases gap with ai|bi
    · have ur := op_gap_difference w hx hk hv (ag_distrib w ai fa fk fb) (an_swap w xv) xx kr vv
      exact cd_diff w hq hr qn qm (bezout_translate w ur (an_swap w ue) (an_swap w le))
    have lr := op_gap_difference w hv hk hx (ag_distrib w bi fb fk fa) xv vv kr xx
    exact cd_diff w hq hr qm qn (bezout_translate w lr (an_swap w le) (an_swap w ue))
  have fx : CountDvd Q e o F x := ⟨a,ha,fa⟩
  have qj := op_near_cancel w hx xx ue hq qn hF fx hj (op_reassociate w fk ij kr) qr
  have qt := op_near_cancel w hx xx ue hq qn hi (cd_trans w div fx) ht ij qj
  exact op_near_cancel w hx xx ue hq qn hF fx hs ft qt

#print axioms op_near_unit
#print axioms op_near_cancel
#print axioms op_near_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
