import AbcRayLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d j n p s t u x z Y : X}

/-- If p^u divides p·d but misses a positive divisor c of p·d,
    the cofactor of c must contain p. Thus c already divides d. -/
theorem abc_layer_strip (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pu : rpow_at Q e o p u b)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (pd : am_mul Q e o p d z) (bz : CountDvd Q e o b z)
    (cz : CountDvd Q e o c z) (miss : ¬ CountDvd Q e o b c) :
    CountDvd Q e o c d := by
  obtain ⟨h,hh,ch⟩ := cz
  have hc' := aq_comm w ch (cd_axis w hh)
  have ph := (cd_decide w hp.1 hh).resolve_right (by
    intro no
    have nh : ¬ SameRow Q h o := fun ho => no (cd_zero w hp.1 ho)
    exact miss ((abc_fold_witness_strip w hp hh nh no hc nc hc' pu).mpr bz))
  obtain ⟨k,_,pc⟩ := cd_mul w hp.1 hc
  exact abc_dvd_cancel w hp.2.1 pc pd (abc_dvd_product w ph (cd_self w hc) pc hc') hc

/-- The (n+1)st copy of p in the least input is forced by a selected
    height carrying at least 2n+1 copies. This includes n = 0. -/
theorem abc_layer_power (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hY : rc_count Q e o Y)
    (first : AbcFirstInput Q e o j Y x) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (ns : IntrinsicSum Q n e s)
    (nn : IntrinsicSum Q n n t) (tu : IntrinsicSum Q t e u)
    (ps : rpow_at Q e o p s a) (pu : rpow_at Q e o p u b) :
    CountDvd Q e o a x ↔
      ∃ c, rc_count Q e o c ∧ Within Q e o c Y ∧ AbcEarlyHeight Q e o j c ∧
        CountDvd Q e o b c := by
  obtain ⟨r,pr,hr,nr,_⟩ := abc_power w hp.1 hp.2.1 hn
  obtain ⟨R,hR,rr⟩ := cd_mul w hr hr
  have pa := (rpow_step w pr ns).mp ps
  have pR := (rpow_step w (rpow_add w pr pr nn rr) tu).mp pu
  have pass := (first.2.2 x first.1).mpr (cd_self w first.1)
  constructor
  · rintro ⟨h,hh,ah⟩
    obtain ⟨q,hq,rh⟩ := cd_mul w hr hh
    obtain ⟨l,_,pl⟩ := cd_mul w hp.1 hq
    have pq := am_move w pl am_refl am_refl (am_rev (am_assoc w pa rh ah pl))
    have nq : ¬ SameRow Q q o := fun qo => first.2.1 ((am_zero w pq).mpr (.inr qo))
    obtain ⟨W,hW,qq⟩ := cd_mul w hq hq
    obtain ⟨L,hL,pW⟩ := cd_mul w hp.1 hW
    obtain ⟨Z,_,pL⟩ := cd_mul w hp.1 hL
    have xq := am_compose w pq qq pW
    have xx := am_compose w pq (aq_comm w xq (cd_axis w hq)) pL
    have cover := (abc_first_read w xx).mp pass
    have rq : CountDvd Q e o r q := ⟨h,hh,rh⟩
    have bL := abc_dvd_product w (cd_self w hp.1) (abc_dvd_product w rq rq rr qq) pR pW
    have bZ := cd_trans w bL ⟨p,hp.1,aq_comm w pL (cd_axis w hL)⟩
    let T := fun c => AbcEarlyHeight Q e o j c ∧ CountDvd Q e o b c
    have test : ∀ c, rc_count Q e o c → T c ∨ ¬ T c := by
      intro c hc
      rcases abc_quiet_decide w hj hc with pick|skip
      · rcases cd_decide w (abc_power_count w hp.1 pu) hc with bc|miss
        · exact .inl ⟨pick,bc⟩
        exact .inr (fun hit => miss hit.2)
      exact .inr (fun hit => skip hit.1)
    have move : ∀ c d, rc_count Q e o c → rc_count Q e o d → SameRow Q c d → T c → T d :=
      fun _ _ hc hd eq hit => ⟨abc_quiet_move w hc hd eq hit.1,cd_move w hit.2 am_refl eq⟩
    obtain ⟨J,YJ⟩ := (an_group w).reversible.toProbeSum.total Y e
    rcases abc_quiet_scan w T test move (rc_succ hY YJ) with ⟨c,hc,cJ,hit⟩|none
    · exact ⟨c,hc,abc_radix_previous w YJ cJ,hit⟩
    have old : AbcFirstPass Q e o j Y q := by
      refine ⟨W,qq,?_⟩
      intro c hc cY pick
      have cJ := abc_smooth_above w hc (rc_succ hY YJ) cY ⟨e,count_one w,am_one_live w,YJ⟩
      have miss : ¬ CountDvd Q e o b c := fun bc => none c hc cJ ⟨pick,bc⟩
      have cZ := cover c hc cY pick
      obtain ⟨_,_,_,_,_,_,_,pt,_⟩ := (abc_common_height w).mp pick
      have nc := (abc_positive w pt).2.1
      have cL := abc_layer_strip w hp pu hc nc pL bZ cZ miss
      exact abc_layer_strip w hp pu hc nc pW bL cL miss
    have small := cd_drop w hq hp.1 first.2.1 (aq_comm w pq (cd_axis w hq)) hp.2.2.1
    exact (read_no_back w small (divisor_within w first.1 nq ((first.2.2 q hq).mp old))).elim
  rintro ⟨c,hc,cY,pick,bc⟩
  obtain ⟨Z,xx,cover⟩ := pass
  have bZ := cd_trans w bc (cover c hc cY pick)
  have Rp := aq_comm w pR (cd_axis w hR)
  have RZ := cd_trans w (show CountDvd Q e o R b from ⟨p,hp.1,Rp⟩) bZ
  obtain ⟨q,hq,rq⟩ := abc_fan_root w hr nr first.1 first.2.1 rr xx RZ
  obtain ⟨W,_,qq⟩ := cd_mul w hq hq
  have pW := abc_dvd_cancel w (aq_live w rr nr nr) Rp (aq_quad w rq rq rr qq xx) bZ hp.1
  have pq := (count_euclid w hp hq hq qq pW).elim (fun h => h) (fun h => h)
  exact abc_dvd_product w pq (cd_self w hr) pa (aq_comm w rq (cd_axis w hq))

#print axioms abc_layer_strip
#print axioms abc_layer_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
