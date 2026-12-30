import RHSixPeriod
import RHBandGridLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- Test the actual action of every central phase at this weight. -/
def WeightTrivial (Q : X → X → Prop) (e o m : X) :=
  ∀ z, MuSix Q e o z → WeightValue Q e o z m e

theorem weight_flip (w : rw_marked Q e o f M D P)
    (mn : IntrinsicSum Q m n o) (first : WeightTrivial Q e o m) : WeightTrivial Q e o n := by
  intro z root
  obtain ⟨i,j,p,q,mi,ip,jq,eq⟩ := first z root
  have nj := an_swap w (ro_back w (an_swap w mi) mn)
  exact ⟨j,i,q,p,nj,jq,ip,am_move w am_one_left am_refl am_refl
    (am_congr w eq am_one_left am_refl am_refl)⟩

theorem weight_negate (w : rw_marked Q e o f M D P) (mn : IntrinsicSum Q m n o) :
    WeightTrivial Q e o m ↔ WeightTrivial Q e o n :=
  ⟨weight_flip w mn,weight_flip w (an_swap w mn)⟩

theorem weight_tensor (w : rw_marked Q e o f M D P)
    (mn : IntrinsicSum Q m n p) (left : WeightTrivial Q e o m)
    (right : WeightTrivial Q e o n) : WeightTrivial Q e o p :=
  fun z root => weight_value_add w (left z root) (right z root) mn am_one_left

theorem weight_multiple_flip (w : rw_marked Q e o f M D P) (mn : IntrinsicSum Q m n o)
    (first : WeightMultiple Q e o s m) : WeightMultiple Q e o s n := by
  obtain ⟨k,hk,sk⟩ := first
  obtain ⟨l,kl⟩ := (an_group w).reversible.onto k o
  have rs := ad_axis w sk
  obtain ⟨_,sl,_⟩ := am_total w rs l
  exact ⟨l,whole_neg w hk kl,am_move w sl am_refl am_refl
    (an_unique w (ag_distrib w kl sk sl (am_zero_right w rs)) mn)⟩

theorem weight_trivial_of_multiple (w : rw_marked Q e o f M D P) (h : SixCounts Q e a b c d s)
    (mul : WeightMultiple Q e o s m) : WeightTrivial Q e o m := by
  obtain ⟨k,hk,sk⟩ := mul
  have pos {i j : X} (hi : rc_count Q e o i) (si : am_mul Q e o s i j) :
      WeightTrivial Q e o j := by
    intro z root
    have rz := (sixth_live w root).1
    exact weight_unsigned w rz (power_period w ((six_power_iff w h rz).mp root) rz hi si)
  rcases hk with hk|⟨i,hi,ik⟩
  · exact pos hk sk
  have rs := ad_axis w sk
  obtain ⟨_,si,_⟩ := am_total w rs i
  exact weight_flip w (ag_distrib w ik si sk (am_zero_right w rs)) (pos hi si)

/-- The sixth-root action is trivial exactly at multiples of six.
    Necessity uses the constructed primitive phase and count division. -/
theorem weight_descent (w : rw_marked Q e o f M D P) (h : SixCounts Q e a b c d s)
    (hm : Whole Q e o m) : WeightTrivial Q e o m ↔ WeightMultiple Q e o s m := by
  refine ⟨fun fixed => ?_,weight_trivial_of_multiple w h⟩
  obtain ⟨u,v,pair⟩ := sixth_pair w
  obtain ⟨n,en⟩ := (an_group w).reversible.onto e o
  have root : MuSix Q e o u := ⟨n,sixth_cube w pair en,sign_unit w en⟩
  have ru := (sixth_live w root).1
  have pos {i : X} (hi : rc_count Q e o i) (fix : WeightTrivial Q e o i) :
      WeightMultiple Q e o s i := by
    obtain ⟨r,_,pow,_⟩ := rpow_total w ru hi
    have eq := weight_value_unique w root (weight_unsigned w ru pow) (fix u root)
    obtain ⟨j,hj,sj⟩ := sixth_primitive w pair h (rpow_move w pow am_refl am_refl eq)
    exact ⟨j,.inl hj,sj⟩
  rcases hm with hm|⟨i,hi,im⟩
  · exact pos hm fixed
  exact weight_multiple_flip w im (pos hi (weight_flip w (an_swap w im) fixed))

theorem weight_compensate (w : rw_marked Q e o f M D P) (h : SixCounts Q e i j c d s)
    (ha : Whole Q e o a) (hk : rc_count Q e o k) (hx : Whole Q e o x)
    (weight : CentralWeight Q a k m) (sum : IntrinsicSum Q x m p) :
    WeightTrivial Q e o p ↔ WeightMultiple Q e o s p := by
  obtain ⟨_,aa,ak⟩ := weight
  exact weight_descent w h (whole_add w hx (whole_add w (whole_add w ha ha aa) (.inl hk) ak) sum)

/-- For an actual cell on the branching grid, descent of its scalar
    character is exactly evenness of the signed offset r+s-l. -/
theorem band_parity (w : rw_marked Q e o f M D P) (h : SixCounts Q e i j c d n)
    (cell : BandCell Q e o l r s u v) (lab : BandLabel Q r v a k)
    (weight : CentralWeight Q a k z) :
    ∃ x t, Whole Q e o x ∧ IntrinsicSum Q r s t ∧ IntrinsicSum Q l x t ∧
      am_mul Q e o j x z ∧ (WeightTrivial Q e o z ↔ WeightMultiple Q e o i x) := by
  obtain ⟨_,_,hz,x,t,hx,rs,lx,jx⟩ := band_read w h.1 h.2.1 cell lab weight
  obtain ⟨_,_,_,_,ij,_⟩ := six_ranks w h
  have ji := aq_comm w ij (ad_axis w jx)
  have nj := roc_live w (rc_succ (count_one w) h.1) h.2.1
  refine ⟨x,t,hx,rs,lx,jx,(weight_descent w h hz).trans ⟨?_,?_⟩⟩
  · rintro ⟨q,hq,nq⟩
    obtain ⟨y,iy,_⟩ := am_total w (ad_axis w ij) q
    obtain ⟨p,jy,_⟩ := am_total w (ad_axis w jx) y
    exact ⟨q,hq,am_move w iy am_refl am_refl
      ((am_cancel w nj jy jx).mpr (am_rev (am_assoc w ji iy nq jy)))⟩
  rintro ⟨q,hq,iq⟩
  exact ⟨q,hq,am_compose w ji iq jx⟩

#print axioms WeightTrivial
#print axioms weight_flip
#print axioms weight_negate
#print axioms weight_tensor
#print axioms weight_multiple_flip
#print axioms weight_trivial_of_multiple
#print axioms weight_descent
#print axioms weight_compensate
#print axioms band_parity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
