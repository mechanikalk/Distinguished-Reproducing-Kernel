import AbcDirectReading
import AbcDirectPeriod

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d H N : X}

/-- Write j = Rv. Its factor R contributes only two to the radical,
    while the successor q contributes only p. Hence Ns ≤ N(2p)v ≤ j
    even under the simultaneous residue conditions on the two roots. -/
theorem abc_direct_tall (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hH : rc_count Q e o H)
    (dH : Within Q e o d H) (hN : rc_count Q e o N) :
    ∃ j q m s A, AbcPoint Q e o e j q m s ∧ AbcFoldPair Q e o H d e q ∧
      am_mul Q e o N s A ∧ Smaller Q e o A q := by
  obtain ⟨p,R,j,q,K,F,hp,dp,NK,hR,FR,hj,nj,ej,⟨v,hv,Rv⟩,pair,high,low⟩ :=
    abc_direct_period w two hH dH hN
  have hd := abc_leg_two_prime w two
  have he := count_one w
  have hq := count_add w he hj ej
  have nq := abc_add_live w he hj (am_one_live w) ej
  have cop : CountCoprime Q e o e j := by
    rintro i hi ⟨k,hk,ik⟩ _
    exact (factor_one w hi hk ik).1
  obtain ⟨m,hm,jq⟩ := cd_mul w hj hq
  obtain ⟨s,rad⟩ := abc_radical_exists w hm (aq_live w jq nj nq)
  have point : AbcPoint Q e o e j q m s :=
    ⟨he,hj,am_one_live w,nj,cop,ej,⟨j,am_one_left,jq⟩,rad⟩
  have hK := count_mul w hd.1 hp.1 dp
  have hF := count_mul w hN hK NK
  obtain ⟨u,hu,Kv⟩ := cd_mul w hK hv
  obtain ⟨y,_,Nu⟩ := cd_mul w hN hu
  obtain ⟨A,hA,Ns⟩ := cd_mul w hN rad.1
  have div := abc_growth_radical w hd.1 hp.1 hR hv hq dp Kv Rv jq high low rad
  have nv : ¬ SameRow Q v o := fun vo => nj ((am_zero w Rv).mpr (.inr vo))
  have su := divisor_within w rad.1 (aq_live w Kv (aq_live w dp hd.2.1 hp.2.1) nv) div
  have Ay := abc_mul_mono w hN hu (abc_within_self w N) su Ns Nu
  have yj := abc_mul_mono w hF hv FR (abc_within_self w v) (am_compose w NK Kv Nu) Rv
  exact ⟨j,q,m,s,A,point,pair,Ns,abc_smooth_above w hA hq (within_trans w Ay yj)
    ⟨e,he,am_one_live w,an_swap w ej⟩⟩

#print axioms abc_direct_tall
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
