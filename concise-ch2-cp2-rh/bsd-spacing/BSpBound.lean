import BSpMix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F : X → X → Prop}
variable {e o f k b : X}

/-- One bound works for every prefix through b and every clearing
    factor l. At a new index d, its multiplier q satisfies q ≤ d q = l. -/
theorem bsp_prefix_bound (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : rc_count Q e o k) (hb : rc_count Q e o b) :
    ∃ c, rc_count Q e o c ∧ ∀ d l s y, rc_count Q e o d → Within Q e o d b →
      rc_count Q e o l → BOScan Q e o (BSpSlice Q e o F l) o d s →
      am_mul Q e o k s y → ∀ r, am_mul Q e o c l r → Box Q e o y r := by
  refine rc_induct hb (fun i => ∃ c, rc_count Q e o c ∧ ∀ d l s y,
    rc_count Q e o d → Within Q e o d i → rc_count Q e o l →
    BOScan Q e o (BSpSlice Q e o F l) o d s → am_mul Q e o k s y →
    ∀ r, am_mul Q e o c l r → Box Q e o y r) ?_ ?_
  · intro i io
    refine ⟨o,rc_null am_refl,?_⟩
    rintro d l s y hd ⟨a,ha,da⟩ _ scan ks r ol
    have dz := (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl io).mp da)).1
    have yo := (am_zero w ks).mpr (.inr (bk_empty w dz scan))
    have ro := (am_zero w ol).mpr (.inl am_refl)
    exact ⟨r,rc_null ro,bo_inside w,.inl (am_trans yo (am_rev ro))⟩
  rintro i j hi ⟨c,hc,old⟩ ij
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨x,jx⟩ := data.1 j hj nj
  obtain ⟨z,kx,_⟩ := am_total w (cd_axis w hk) x
  obtain ⟨m,hm,box⟩ : ∃ m, rc_count Q e o m ∧ Box Q e o z m := by
    rcases whole_mul w (.inl hk) (data.2.1 j x hj nj jx) kx with hz|⟨m,hm,mz⟩
    · exact ⟨z,hz,be_self w hz⟩
    exact ⟨m,hm,m,hm,bo_inside w,.inr mz⟩
  obtain ⟨b',cm⟩ := (an_group w).reversible.toProbeSum.total c m
  refine ⟨b',count_add w hc hm cm,?_⟩
  intro d l s y hd bound hl scan ks r bl
  obtain ⟨u,_,cl⟩ := cd_mul w hc hl
  obtain ⟨v,hv,ml⟩ := cd_mul w hm hl
  have uv := ad_right w (an_group w) cm cl ml bl
  rcases hs_row_cases w d j with dj|ne
  · have nd := fun dz => nj (am_trans (am_rev dj) dz)
    obtain ⟨a,h,ha,prev,ad,step⟩ := (bo_cases scan).resolve_left (fun zero => nd zero.1)
    obtain ⟨_,t,⟨q,g,hq,dq,dg,qg⟩,ht⟩ := step.resolve_right
      (fun miss => miss.1 (cd_zero w hd am_refl))
    obtain ⟨p,kh,_⟩ := am_total w (cd_axis w hk) h
    obtain ⟨f',kt,_⟩ := am_total w (cd_axis w hk) t
    have ai : Within Q e o a i := ⟨o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr (rc_injective w ad ij dj)⟩
    have ql := be_mono w hq (be_pos w hd nd) (am_one_right w (cd_axis w hq))
      (aq_comm w dq (cd_axis w hq))
    have xg := data.2.2 j d x g hj nj (am_rev dj) jx dg
    have qz := packet_commute w (am_move w kx am_refl xg am_refl) qg kt
    exact be_plus w (old a l h p ha ai hl prev kh u cl)
      (bq_box_mul w (be_extent w ql (be_self w hq)) box qz (aq_comm w ml (cd_axis w hl)))
      (ag_distrib w ht kh kt ks) uv
  exact be_extent w ⟨v,hv,uv⟩ (old d l s y hd (bqh_back w ij bound ne) hl scan ks u cl)

#print axioms bsp_prefix_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
