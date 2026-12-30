import BSpBound
import BSpCost
import BSpAbel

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

/-- Control every sufficiently late signed prefix on its own clearing
    scale. Both signs are tested, including the initial unit. -/
def BSpSmall (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ c, rc_count Q e o c ∧
    ∀ d l s y, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o c d →
      rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o d l →
      BOScan Q e o (BSpSlice Q e o F l) o d s → am_mul Q e o k s y → Box Q e o y l

/-- At most c early gaps, each costing at most n times h times l. -/
theorem bsp_early (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (hh : rc_count Q e o h)
    (hv : rc_count Q e o v) (vc : Within Q e o v c)
    (ch : am_mul Q e o c h b) (bn : Within Q e o b n)
    (hl' : am_mul Q e o h l E) (nE : am_mul Q e o n E N)
    (vN : am_mul Q e o v N z) (nn : am_mul Q e o n n r)
    (lr : am_mul Q e o l r t) : Within Q e o z t := by
  obtain ⟨x,hx,vh⟩ := cd_mul w hv hh
  obtain ⟨y,_,xl⟩ := cd_mul w hx hl
  obtain ⟨u,_,ln⟩ := cd_mul w hl hn
  have xn := within_trans w (be_mono w hh vc (aq_comm w vh (cd_axis w hh))
    (aq_comm w ch (cd_axis w hh))) bn
  exact be_mono w hn (be_mono w hl xn (aq_comm w xl (cd_axis w hl)) ln)
    (packet_commute w (bhc_assoc w vh hl' xl) nE vN) (packet_commute w ln nn lr)

theorem bsp_sufficient (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (small : BSpSmall Q e o F) :
    BOThin Q e o (BODiv Q e o F) := by
  intro k hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨j,hj,pk⟩ := cd_mul w (rc_succ (count_one w) two) hk
  obtain ⟨c,hc,late⟩ := small j hj (aq_live w pk (ri_two_live w two) nk)
  obtain ⟨h,hh,early⟩ := bsp_prefix_bound w data hj hc
  obtain ⟨b,hb,ch⟩ := cd_mul w hc hh
  refine ⟨b,hb,?_⟩
  intro n u y r hn nz bn total ku nn
  have hr := count_mul w hn hn nn
  have hu := bo_signed w (bo_sum_data w (bo_repeat_data w data)) total
  obtain ⟨v,ju,_⟩ := am_total w (cd_axis w hj) u
  refine bb_middle_half w two hk pk hu hr ku ju ?_
  intro t rr
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hn
  obtain ⟨m,first⟩ := (bk_at_data w (ba_ones w) hn).1 e (count_one w) (am_one_live w)
  obtain ⟨a,lu,_⟩ := am_total w (cd_axis w hl) u
  have mix := bsp_abel w data hn hl cover first total lu
  obtain ⟨E,hE,hl'⟩ := cd_mul w hh hl
  obtain ⟨N,_,nE⟩ := cd_mul w hn hE
  obtain ⟨i,x,Y,Z,T,hi,_,ic,ja,lm,iN,YZ,box⟩ :=
    bsp_cost w hn hl hj hc hE nE
      (fun d s q hd dc scan jq => early d l s q hd dc hl scan jq E hl')
      (fun d s q hd nd cd dn scan jq => late d l s q hd nd cd hl nl
        (fun z hz nz zd => cover z hz nz (within_trans w zd dn)) scan jq) mix
  obtain ⟨R,_,lr⟩ := cd_mul w hl hr
  obtain ⟨W,_,lt⟩ := cd_mul w hl (count_add w hr hr rr)
  obtain ⟨_,U,em,mr⟩ := ba_triangle w (count_one w) (am_one_live w) hn nn first
  obtain ⟨d,hd,Yd⟩ := be_mono w hl (within_trans w
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_congr w am_one_left em am_refl am_refl)⟩ mr) lm lr
  obtain ⟨g,hg,Zg⟩ := bsp_early w hn hl hh hi ic ch bn hl' nE iN nn lr
  obtain ⟨q,dg⟩ := plus d g
  exact be_drop w hl nl (count_add w hr hr rr) (whole_mul w (.inl hj) hu ju)
    (packet_commute w ju lu ja) lt (be_extent w
      ⟨q,count_add w hd hg dg,bp_grid w Yd Zg (ag_distrib w rr lr lr lt) YZ dg⟩ box)

#print axioms BSpSmall
#print axioms bsp_early
#print axioms bsp_sufficient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
