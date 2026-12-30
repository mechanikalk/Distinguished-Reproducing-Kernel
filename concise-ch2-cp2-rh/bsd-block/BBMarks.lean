import BBInitial
import BBLower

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- A margin at the first spacing and p ≥ s suffice for the entire power column. -/
theorem bb_base_rate (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (hs : rc_count Q e o s) (sp : Within Q e o s p)
    (margin : ∀ v t, BUCoeff Q e o A B h p v → IntrinsicSum Q v s t → Within Q e o t p) :
    BBRate Q e o p s (BUCoeff Q e o A B h) := by
  have data := bu_data w (bu_law w hA hB hh)
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have out := bl_data w data
  intro k d b x y t pow pd dx by' sx
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  rcases rpow_cases pow with ⟨_,de⟩|⟨i,u,prev,_,pu⟩
  · have xe := out.2.2 d e x e hd nd de dx (bl_weight_one w)
    have ts := am_congr w sx (am_one_right w (cd_axis w hs)) am_refl xe
    have pb := am_congr w (am_one_right w (cd_axis w hp.1)) pd am_refl (am_rev de)
    obtain ⟨v,pv⟩ := data.1 p hp.1 hp.2.1
    obtain ⟨a,pa⟩ := out.1 p hp.1 hp.2.1
    obtain ⟨l,vs⟩ := (an_group w).reversible.toProbeSum.total v s
    have va := bl_prime w data one out (bl_reproduce w data one) hp pv pa
    obtain ⟨j,hj,sj⟩ := be_skip w (an_swap w vs) (an_swap w va) (margin v l pv vs)
    exact ⟨count_move w (count_one w) (am_rev xe),j,hj,
      (ag_rows w (am_rev ts) am_refl (out.2.2 p b a y hp.1 hp.2.1 pb pa by')).mp sj⟩
  obtain ⟨N,grid,hN,_⟩ := bu_count w hA hB hp
  obtain ⟨hx,val⟩ := bb_value w hA hB hh hp keep grid prev pu dx
  have hu := (tally_input w ((multiplicity_power w hp prev p).1 am_refl)).1
  obtain ⟨v,_,uN⟩ := cd_mul w hu hN
  obtain ⟨l,_,px⟩ := cd_mul w hp.1 hx
  have tl := be_mono w hx sp (aq_comm w sx (cd_axis w hx)) (aq_comm w px (cd_axis w hx))
  rcases (bb_value w hA hB hh hp keep grid pow pd by').2 with ⟨de,_⟩|⟨_,dN⟩
  · exact False.elim (hp.2.2.1 (factor_one w hp.1 hu (am_move w pu am_refl am_refl de)).1)
  obtain ⟨a,_,pv⟩ := cd_mul w hp.1 (count_mul w hu hN uN)
  have ay := am_congr w (am_compose w pu uN pv) dN am_refl am_refl
  exact ⟨hx,within_trans w tl (be_mono w hp.1 (bb_ceiling w val uN) px
    (am_move w pv am_refl am_refl ay))⟩

/-- The exceptional primes depend on the requested rate and depth, never on the exponent. -/
theorem bb_marks (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (free : BUIndependent Q e o A B l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j G) (hr : rc_count Q e o r) :
    BVOutside Q e o (fun p => BBRate Q e o p r G) := by
  obtain ⟨i,hi,il⟩ := (rc_cases hl).resolve_left nl
  have marks := bk_marks w ((bu_advance w hi il).mp free)
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := bu_data w (bu_law w hA hB hh)
  obtain ⟨s,rj⟩ := (an_group w).reversible.toProbeSum.total r j
  have hs := count_add w hr (bo_layer w data path).1 rj
  obtain ⟨m,hm,nm,all⟩ := count_common_multiple w hs
  have margin := bk_margin w hA hB mask nh marks hs (bo_begin (n := o) am_refl)
  refine bv_map (bv_join w (bv_keep hh nh) (bv_join w (bv_keep hm nm) margin)) ?_
  rintro p hp ⟨keep,pm,room⟩
  have sp : Within Q e o s p := by
    obtain ⟨a,ha,sa|pa⟩ := rc_distance w hs hp.1
    · exact ⟨a,ha,sa⟩
    exact False.elim (pm (all p hp.1 hp.2.1 ⟨a,ha,pa⟩))
  exact bb_rate w data (bu_start am_refl am_refl) hp hr path rj
    (bb_base_rate w hA hB hh hp keep hs sp room)

#print axioms bb_base_rate
#print axioms bb_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
