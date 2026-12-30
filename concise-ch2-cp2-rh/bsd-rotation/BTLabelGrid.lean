import BTLabel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p x m t k l : X}

/-- The predecessor of each step is either below p or is p plus
    a count below p. Both ranges include the blank input. -/
theorem bt_label_all (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (pp : IntrinsicSum Q p p m)
    (seen : BQSeen Q e o (rc_count Q e o) m t) :
    ∃ k, rc_count Q e o k ∧ Smaller Q e o k p ∧ BTLabel Q e o p x t k := by
  have reduce {y : X} (hy : rc_count Q e o y) :
      ∃ k, rc_count Q e o k ∧ Smaller Q e o k p ∧ CongruentCount Q e o p y k := by
    obtain ⟨_,k,hi,hk,kp,_,pi,ak⟩ := residue_exists w hy hp.1 hp.2.1
    exact ⟨k,hk,kp,residue_symm (residue_add_multiple w hk hp.1 hp.2.1 hi pi (an_swap w ak))⟩
  obtain ⟨u,hu,ue⟩ := (rc_cases seen.1).resolve_left seen.2.1
  have split : Smaller Q e o u p ∨ Within Q e o p u := by
    obtain ⟨d,hd,ud|pd⟩ := rc_distance w hu hp.1
    · rcases rc_cases hd with blank|⟨_,hv,ve⟩
      · exact .inr ⟨d,hd,(rc_add_zero w blank).mpr (am_rev ((rc_add_zero w blank).mp ud))⟩
      exact .inl ⟨d,hd,roc_live w hv ve,ud⟩
    exact .inr ⟨d,hd,pd⟩
  rcases split with up|⟨r,hr,pr⟩
  · obtain ⟨b,hb,uu⟩ := cd_mul w hu hu
    obtain ⟨k,hk,kp,bk⟩ := reduce hb
    exact ⟨k,hk,kp,u,b,hu,up,uu,.inl ⟨ue,bk⟩⟩
  obtain ⟨v,hv,nv,uv⟩ := bh_up w ⟨e,count_one w,am_one_live w,ue⟩ seen.2.2.1
  have rp : Smaller Q e o r p := ⟨v,hv,nv,an_swap w (az_difference w uv pp pr)⟩
  obtain ⟨b,hb,rr⟩ := cd_mul w hr hr
  obtain ⟨c,hc,xb⟩ := cd_mul w hx hb
  obtain ⟨k,hk,kp,ck⟩ := reduce hc
  exact ⟨k,hk,kp,r,b,hr,rp,rr,.inr ⟨u,c,pr,ue,xb,ck⟩⟩

/-- A step cannot belong to both ranges. Inside either range its
    input and the remainder of the product are unique as rows. -/
theorem bt_label_one (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (left : BTLabel Q e o p x t k) (right : BTLabel Q e o p x t l)
    (kp : Smaller Q e o k p) (lp : Smaller Q e o l p) : SameRow Q k l := by
  have close {a b : X} (ak : CongruentCount Q e o p a k) (bl : CongruentCount Q e o p b l)
      (ab : SameRow Q a b) : SameRow Q k l := by
    obtain ⟨ha,hk⟩ := residue_counts w hp.1 ak
    have same := residue_of_row w hp.1 hp.2.1 ha ab
    exact residue_small_eq w hp.1 hk (residue_counts w hp.1 bl).2 kp lp
      (residue_trans w hp.1 (residue_symm ak) (residue_trans w hp.1 same bl))
  obtain ⟨r,a,hr,rp,rr,first⟩ := left
  obtain ⟨s,b,hs,sp,ss,second⟩ := right
  rcases first with ⟨re,ak⟩|⟨u,c,pr,ue,xa,ck⟩
  · rcases second with ⟨se,bl⟩|⟨v,_,ps,ve,_,_⟩
    · have rs := rc_injective w re se am_refl
      exact close ak bl (am_congr w rr ss rs rs)
    have vr := rc_injective w ve re am_refl
    exact (read_no_back w rp ⟨s,hs,(ag_rows w am_refl am_refl vr).mp ps⟩).elim
  rcases second with ⟨se,_⟩|⟨v,d,ps,ve,xb,dl⟩
  · have us := rc_injective w ue se am_refl
    exact (read_no_back w sp ⟨r,hr,(ag_rows w am_refl am_refl us).mp pr⟩).elim
  have rs := (an_group w).cancel pr ps (rc_injective w ue ve am_refl)
  exact close ck dl (am_congr w xa xb am_refl (am_congr w rr ss rs rs))

#print axioms bt_label_all
#print axioms bt_label_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
