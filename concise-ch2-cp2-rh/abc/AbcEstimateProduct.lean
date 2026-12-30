import AbcChainLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c g h k r s t : X}

/-- At the same index, multiplying two estimates multiplies their
    heights, their bases and their multipliers separately. -/
theorem abc_estimate_product (w : rw_marked Q e o f M D P) {A B C : X}
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hr : rc_count Q e o r) (hs : rc_count Q e o s)
    (hA : rc_count Q e o A) (hB : rc_count Q e o B)
    (ab : am_mul Q e o a b c) (rs : am_mul Q e o r s t) (AB : am_mul Q e o A B C)
    (left : AbcEstimate Q e o a r k A) (right : AbcEstimate Q e o b s k B) :
    AbcEstimate Q e o c t k C := by
  rintro x y z ⟨ck,⟨l,kl,tl⟩,Cy⟩
  obtain ⟨u,_,ak,_⟩ := rpow_total w (cd_axis w ha) (rpow_count ck)
  obtain ⟨v,_,bk,_⟩ := rpow_total w (cd_axis w hb) (rpow_count ck)
  obtain ⟨p,_,rl,_⟩ := rpow_total w (cd_axis w hr) (rpow_count tl)
  obtain ⟨q,_,sl,_⟩ := rpow_total w (cd_axis w hs) (rpow_count tl)
  obtain ⟨i,_,Ap⟩ := cd_mul w hA (abc_power_count w hr rl)
  obtain ⟨j,hj,Bq⟩ := cd_mul w hB (abc_power_count w hs sl)
  have uv := (rpow_product w ab ak bk).mp ck
  have pq := (rpow_product w rs rl sl).mp tl
  exact abc_mul_mono w (abc_power_count w ha ak) hj
    (left u p i ⟨ak,⟨l,kl,rl⟩,Ap⟩) (right v q j ⟨bk,⟨l,kl,sl⟩,Bq⟩)
    uv (aq_quad w AB pq Ap Bq Cy)

theorem abc_estimate_unit (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    AbcEstimate Q e o e e k e := by
  rintro x y z ⟨ek,⟨l,kl,el⟩,ey⟩
  have yz := am_congr w am_one_left ey am_refl am_refl
  exact abc_power_step w (count_one w) (count_one w) (am_one_live w) (abc_within_self w e)
    hk kl ek (rpow_move w el am_refl am_refl yz)

theorem abc_estimate_move (w : rw_marked Q e o f M D P)
    (bound : AbcEstimate Q e o a r k h) (ab : SameRow Q a b)
    (rs : SameRow Q r s) (hg : SameRow Q h g) : AbcEstimate Q e o b s k g := by
  rintro x y z ⟨bk,sl,gy⟩
  exact abc_estimate_rows w ab rs bound x y z
    ⟨bk,sl,am_move w gy (am_rev hg) am_refl am_refl⟩

#print axioms abc_estimate_product
#print axioms abc_estimate_unit
#print axioms abc_estimate_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
