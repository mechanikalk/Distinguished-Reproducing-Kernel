import OPWideAgreement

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

/-- One earlier column carries the entire cofactor. Every common
    divisor seen at any earlier even input occurs there. -/
theorem op_wide_prior (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (first : OPFirstRow Q e o i x p)
    (hq : rc_count Q e o q) (pq : am_mul Q e o p q n)
    (hy : rc_count Q e o y) (even : CountEven Q e o y) (yx : Smaller Q e o y x)
    (sy : IntrinsicSum Q s y x) (qs : CountDvd Q e o q s) :
    ∃ v, OPColumnReturn Q e i y v ∧ CountGCD Q e o v n q ∧
      ∀ j r c, rc_count Q e o j → CountEven Q e o j → Smaller Q e o j x →
        OPColumnReturn Q e i j r → rc_count Q e o c → CountDvd Q e o c r →
        CountDvd Q e o c n → CountDvd Q e o c v := by
  obtain ⟨A,B,pair,ep,imm,_,miss⟩ := first
  have hp := (count_prime_motion w).mpr ⟨A,B,pair,ep,imm⟩
  have cover := (count_action_cover w pair ep).mpr imm
  have nq : ¬ SameRow Q q o :=
    fun qo => roc_live w (count_mul w hx hx xx) ae ((am_zero w pq).mpr (.inr qo))
  obtain ⟨k,hk,qk⟩ := qs
  have same := residue_add_multiple w hy hq nq hk qk (an_swap w sy)
  obtain ⟨b,hb,yy⟩ := cd_mul w hy hy
  obtain ⟨v,be⟩ := (an_group w).reversible.toProbeSum.total b e
  have vn := residue_add_right w hq nq (residue_mul w hq nq same same yy xx) (count_one w) be ae
  have qv := residue_dvd_transport w hq (residue_symm vn) ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
  have hit := (op_column_return w hi hy yy be v).mpr am_refl
  have cop := op_image_coprime w hp.1 cover (fun pv =>
    miss y v hy even yx hit ((count_image_action w pair ep v).mpr pv))
  refine ⟨v,hit,op_cofactor_gcd w (rc_succ hb be) hq nq qv hp.1 (aq_comm w pq (cd_axis w hq)) cop,?_⟩
  intro j r c hj ej jx ret hc cr cn
  have free := op_image_coprime w hp.1 cover (fun pr =>
    miss j r hj ej jx ret ((count_image_action w pair ep r).mpr pr))
  obtain ⟨u,_,pc⟩ := cd_mul w hp.1 hc
  have unit : CountCoprime Q e o p c := fun d hd dp dc => free d hd (cd_trans w dc cr) dp
  have un := crt_product_dvd w hp.1 hc pc unit ⟨q,hq,pq⟩ cn
  exact cd_trans w (op_unscale w hp.2.1 hc pc pq un) qv

#print axioms op_wide_prior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
