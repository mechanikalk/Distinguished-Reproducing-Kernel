import BRvMean

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P H : X → X → Prop}
variable {e o f m p j c : X}

/-- For one magnification m, it suffices to control the late reciprocal
    prefixes at 2m. Choose one clearing count for every prefix through
    the endpoint and for all the consecutive triple products there. -/
theorem brv_head (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (hm : rc_count Q e o m) (_nm : ¬ SameRow Q m o)
    (two : IntrinsicSum Q e e p) (pm : am_mul Q e o p m j) (hc : rc_count Q e o c)
    (late : ∀ d l s y, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o c d →
      rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o d l → BCnCovers Q e o d l →
      BOScan Q e o (BSpSlice Q e o H l) o d s → am_mul Q e o j s y → Box Q e o y l) :
    ∃ b, rc_count Q e o b ∧
      ∀ n u y s, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
        BOTotal Q e o (BODiv Q e o H) n u → am_mul Q e o m u y →
        am_mul Q e o n n s → Box Q e o y s := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hj := count_mul w (rc_succ (count_one w) two) hm pm
  obtain ⟨h,hh,early⟩ := bsp_prefix_bound w data hj hc
  obtain ⟨b,hb,ch⟩ := cd_mul w hc hh
  refine ⟨b,hb,?_⟩
  intro n u y r hn _ bn total mu nn
  have hr := count_mul w hn hn nn
  have hu := bo_signed w (bo_sum_data w (bo_repeat_data w data)) total
  obtain ⟨v,ju,_⟩ := am_total w (cd_axis w hj) u
  refine bb_middle_half w two hm pm hu hr mu ju ?_
  intro t rr
  obtain ⟨l,hl,nl,triples⟩ := bcn_mass_cover w hn
  have cover := brv_mean_cover w triples
  obtain ⟨a,first⟩ := (bk_at_data w (ba_ones w) hn).1 e (count_one w) (am_one_live w)
  obtain ⟨v',lu,_⟩ := am_total w (cd_axis w hl) u
  have mix := bsp_abel w data hn hl cover first total lu
  obtain ⟨E,hE,hl'⟩ := cd_mul w hh hl
  obtain ⟨N,_,nE⟩ := cd_mul w hn hE
  obtain ⟨i,x,Y,Z,T,hi,_,ic,jv,la,iN,YZ,box⟩ :=
    bsp_cost w hn hl hj hc hE nE
      (fun d s q hd dc scan jq => early d l s q hd dc hl scan jq E hl')
      (fun d s q hd nd cd dn scan jq => late d l s q hd nd cd hl nl
        (fun z hz nz zd => cover z hz nz (within_trans w zd dn))
        (fun z a g x v hz nz zd => triples z a g x v hz nz (within_trans w zd dn)) scan jq) mix
  obtain ⟨R,_,lr⟩ := cd_mul w hl hr
  obtain ⟨W,_,lt⟩ := cd_mul w hl (count_add w hr hr rr)
  obtain ⟨_,U,ea,ar⟩ := ba_triangle w (count_one w) (am_one_live w) hn nn first
  obtain ⟨d,hd,Yd⟩ := be_mono w hl (within_trans w
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_congr w am_one_left ea am_refl am_refl)⟩ ar) la lr
  obtain ⟨g,hg,Zg⟩ := bsp_early w hn hl hh hi ic ch bn hl' nE iN nn lr
  obtain ⟨q,dg⟩ := plus d g
  exact be_drop w hl nl (count_add w hr hr rr) (whole_mul w (.inl hj) hu ju)
    (packet_commute w ju lu jv) lt (be_extent w
      ⟨q,count_add w hd hg dg,bp_grid w Yd Zg (ag_distrib w rr lr lr lt) YZ dg⟩ box)

#print axioms brv_head
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
