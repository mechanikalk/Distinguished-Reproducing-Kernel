import BGrBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p c n : X}

/-- Keep the same power while the endpoint is below the upper bound.
    When it reaches that bound, multiplying the power by p turns the
    former upper bound into the new lower bound. -/
theorem bgr_scale (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ne : ¬ SameRow Q p e)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hn : rc_count Q e o n) (cn : Within Q e o c n) :
    ∃ i d r u v l, rpow_at Q e o p i d ∧ rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      am_mul Q e o d d r ∧ am_mul Q e o c r u ∧ Within Q e o u n ∧
      am_mul Q e o p p v ∧ am_mul Q e o v u l ∧ Within Q e o n l := by
  obtain ⟨v,hv,pp⟩ := cd_mul w hp hp
  have nv := aq_live w pp np np
  have ve : ¬ SameRow Q v e :=
    fun eq => ne (factor_one w hp hp (am_move w pp am_refl am_refl eq)).1
  have grow : ∀ x y, rc_count Q e o x → ¬ SameRow Q x o →
      am_mul Q e o v x y → Smaller Q e o x y :=
    fun _ _ hx nx vx => cd_drop w hx hv (aq_live w vx nv nx) (aq_comm w vx (cd_axis w hx)) ve
  have band : ∃ i d r u l, rpow_at Q e o p i d ∧ rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      am_mul Q e o d d r ∧ am_mul Q e o c r u ∧ Within Q e o u n ∧
      am_mul Q e o v u l ∧ Smaller Q e o n l := by
    refine rc_induct hn (fun a => Within Q e o c a →
      ∃ i d r u l, rpow_at Q e o p i d ∧ rc_count Q e o d ∧ ¬ SameRow Q d o ∧
        am_mul Q e o d d r ∧ am_mul Q e o c r u ∧ Within Q e o u a ∧
        am_mul Q e o v u l ∧ Smaller Q e o a l) ?_ ?_ cn
    · rintro a ao ⟨g,hg,cg⟩
      exact (nc (ro_proper w (roc_nonnegative w hc) (roc_nonnegative w hg)
        ((ag_rows w am_refl am_refl ao).mp cg)).1).elim
    intro a b ha ih ab cb
    rcases hs_row_cases w c b with same|diff
    · obtain ⟨l,_,vc⟩ := cd_mul w hv hc
      obtain ⟨g,hg,ng,cg⟩ := grow c l hc nc vc
      exact ⟨o,e,e,c,l,rpow_zero (cd_axis w hp),count_one w,am_one_live w,
        am_one_left,am_one_right w (cd_axis w hc),cb,vc,
        g,hg,ng,(ag_rows w same am_refl am_refl).mp cg⟩
    obtain ⟨i,d,r,u,l,power,hd,nd,dd,cr,ua,vu,g,hg,ng,ag⟩ := ih (bqh_back w ab cb diff)
    obtain ⟨j,hj,ej⟩ := be_pos w hg ng
    have bj := defect_assoc w ab ej ag
    rcases hs_row_cases w j o with jo|nj
    · have bl := (rc_add_zero w jo).mp bj
      obtain ⟨k,ik⟩ := (an_group w).reversible.toProbeSum.total i e
      obtain ⟨m,hm,pd⟩ := cd_mul w hp hd
      obtain ⟨s,_,mm⟩ := cd_mul w hm hm
      have cs := packet_commute w (aq_quad w pd pd pp dd mm) cr vu
      have hl := count_mul w hv (count_mul w hc (count_mul w hd hd dd) cr) vu
      have nl := aq_live w vu nv (aq_live w cr nc (aq_live w dd nd nd))
      obtain ⟨t,_,vl⟩ := cd_mul w hv hl
      exact ⟨k,m,s,l,t,rpow_succ power ik pd,hm,aq_live w pd np nd,mm,cs,
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev bl)⟩,vl,
        bh_then w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr bl⟩ (grow l t hl nl vl)⟩
    exact ⟨i,d,r,u,l,power,hd,nd,dd,cr,within_trans w ua ⟨e,count_one w,ab⟩,vu,j,hj,nj,bj⟩
  obtain ⟨i,d,r,u,l,power,hd,nd,dd,cr,un,vu,g,hg,_,ng⟩ := band
  exact ⟨i,d,r,u,v,l,power,hd,nd,dd,cr,un,pp,vu,g,hg,ng⟩

#print axioms bgr_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
