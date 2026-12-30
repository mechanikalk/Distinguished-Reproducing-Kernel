import AbcParcelLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h f' k m H d b g c v x y z : X}

/-- For d = k+j the occurrence estimate gives d^k ≤ k^k·2^(d−1).
    The latter power is at most 2^k·b^j. Multiplication by the bound
    c^k ≤ 2^k·b^k leaves the common coefficient (4k)^k. -/
theorem abc_lift_cost (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (four : am_mul Q e o h h f')
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (fk : am_mul Q e o f' k m) (mk : rpow_at Q e o m k H)
    (hd : rc_count Q e o d) (kd : Within Q e o k d)
    (hb : rc_count Q e o b) (tb : Within Q e o h b) (bb : IntrinsicSum Q b b g)
    (hc : rc_count Q e o c) (cg : Within Q e o c g)
    (cd : am_mul Q e o c d v) (vk : rpow_at Q e o v k x)
    (bd : rpow_at Q e o b d y) (Hy : am_mul Q e o H y z) : Within Q e o x z := by
  have ph := abc_leg_two_prime w two
  obtain ⟨j,hj,kj⟩ := kd
  have nd := abc_add_live w hk hj nk kj
  obtain ⟨i,hi,id'⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨K,kk,hK,_⟩ := abc_power w hk nk hk
  obtain ⟨A,dk,_,_⟩ := abc_power w hd nd hk
  obtain ⟨a,hi',ha,_⟩ := abc_power w ph.1 ph.2.1 hi
  obtain ⟨u,_,Ka⟩ := cd_mul w hK ha
  have Au := abc_occurrence_cost w hk nk ph hi id' dk kk hi' Ka
  obtain ⟨p,hk',hp,_⟩ := abc_power w ph.1 ph.2.1 hk
  obtain ⟨q,hj',hq,_⟩ := abc_power w ph.1 ph.2.1 hj
  obtain ⟨s,_,pq⟩ := cd_mul w hp hq
  have as' := abc_index_power w ph.1 ph.2.1 ⟨e,count_one w,id'⟩ hi'
    (rpow_add w hk' hj' kj pq)
  obtain ⟨Y,_,bj,_⟩ := rpow_total w (cd_axis w hb) hj
  have hY := abc_power_count w hb bj
  obtain ⟨U,hU,pY⟩ := cd_mul w hp hY
  have aU := within_trans w as' (abc_mul_mono w hp hY (abc_within_self w p)
    (abc_power_mono w ph.1 hb tb hj' bj) pq pY)
  obtain ⟨S,hS,KU⟩ := cd_mul w hK hU
  have AS := within_trans w Au (abc_mul_mono w hK hU (abc_within_self w K) aU Ka KU)
  obtain ⟨B,_,bk,_⟩ := rpow_total w (cd_axis w hb) hk
  obtain ⟨C,_,ck,_⟩ := rpow_total w (cd_axis w hc) hk
  obtain ⟨G,_,pB⟩ := cd_mul w hp (abc_power_count w hb bk)
  have hbg := (ri_double w two).mpr bb
  have CG := abc_power_mono w hc (count_add w hb hb bb) cg ck ((rpow_product w hbg hk' bk).mpr pB)
  obtain ⟨F,_,pp⟩ := cd_mul w hp hp
  have FK := (rpow_product w fk ((rpow_product w four hk' hk').mpr pp) kk).mp mk
  obtain ⟨R,_,Kp⟩ := cd_mul w hK hp
  have pR := aq_quad w pp am_one_left (am_one_right w (cd_axis w hp)) (aq_comm w Kp (cd_axis w hp)) FK
  have RY := am_compose w Kp pY KU
  have BY := (rpow_add_iff w bk bj kj).mp bd
  exact abc_mul_mono w (abc_power_count w hc ck) hS CG AS
    ((rpow_product w cd ck dk).mp vk) (aq_quad w pR BY pB RY Hy)

#print axioms abc_lift_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
