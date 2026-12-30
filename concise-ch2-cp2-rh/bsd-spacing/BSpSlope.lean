import BSpShift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d j n u v x y A B U V : X}

/-- Before the first multiple the quotient and both interpolated totals vanish. -/
theorem bsp_past (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hn : rc_count Q e o n) (lt : Smaller Q e o n d)
    (read : BKAt Q e o (BAOnes Q e) n d v) : SameRow Q v o := by
  have div : CountDivision Q e o d n o n :=
    ⟨rc_null am_refl,hn,lt,o,am_zero_right w (cd_axis w hd),
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1⟩
  obtain ⟨i,q,_,_,_,_,_,_,_,_,hi,iq,actual,_,_,_,old,cur,_,_,_,sa,tb,ab⟩ :=
    bk_interpolate w (ba_ones w) hd nd hn read
  have qo := (residue_unique w hd actual div).1
  have io := (iq.resolve_right (fun ie => roc_live w hi ie qo)).1
  have ao := (am_zero w sa).mpr (.inr (bk_empty w io old))
  have bo := (am_zero w tb).mpr (.inr (bk_empty w qo cur))
  exact am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao

/-- For n = a + d and b = d + 1 the two full shifts end at n and n + 1.
    Dropping the last quotient at the latter endpoint increases the old gap
    by g, where g plus the remainder of n + 1 at b is exactly d. -/
theorem bsp_advance (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (de : IntrinsicSum Q d e b)
    (ha : rc_count Q e o a) (ad : IntrinsicSum Q a d n)
    (first : BKAt Q e o (BAOnes Q e) a d A) (second : BKAt Q e o (BAOnes Q e) a b B)
    (dA : am_mul Q e o d A U) (bB : am_mul Q e o b B V) (gap : IntrinsicSum Q V j U)
    (old : BKAt Q e o (BAOnes Q e) n d x) (next : BKAt Q e o (BAOnes Q e) n b y)
    (dx : am_mul Q e o d x u) (by' : am_mul Q e o b y v) :
    ∃ g z, rc_count Q e o g ∧ Within Q e o g d ∧
      IntrinsicSum Q v g z ∧ IntrinsicSum Q z j u := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hb := rc_succ hd de
  have nb := roc_live w hd de
  have hn := count_add w ha hd ad
  obtain ⟨m,ne⟩ := plus n e
  obtain ⟨t,ae⟩ := plus a e
  have ht := rc_succ ha ae
  obtain ⟨Y,atM⟩ := (bk_at_data w (ba_ones w) (rc_succ hn ne)).1 b hb nb
  have At := bsp_shift w hd nd ha ad ae first old
  have Bt := bsp_shift w hb nb ha (az_rotate w ad de ne) ae second atM
  obtain ⟨q,r,⟨_,hr,⟨l,hl,nl,rl⟩,p,bq,pr⟩,yq⟩ :=
    bsp_quotient w hb nb hn ne next atM
  obtain ⟨g,hg,gl⟩ := (rc_cases hl).resolve_left nl
  obtain ⟨_,rg⟩ := plus r g
  have rd := (ag_rows w am_refl am_refl (rc_injective w (defect_assoc w rg gl rl) de am_refl)).mp rg
  have tg := az_difference w (an_swap w (bp_swap w ad ne ae)) (an_swap w pr) rd
  obtain ⟨i,_,dt⟩ := cd_mul w hd ht
  obtain ⟨k,_,bt⟩ := cd_mul w hb ht
  obtain ⟨s,bY,_⟩ := am_total w (cd_axis w hb) Y
  have Ui := ag_distrib w At dA dt dx
  have Vk := ag_distrib w Bt bB bt bY
  have vp := ag_distrib w yq by' bq bY
  have it := ad_right w grp de dt am_one_left bt
  obtain ⟨z,Vi⟩ := plus V i
  have zt := defect_assoc w Vi it Vk
  have vg := az_difference w (an_swap w vp) (an_swap w zt) tg
  exact ⟨g,z,hg,⟨r,hr,an_swap w rd⟩,vg,bp_swap w gap Ui Vi⟩

/-- At a fixed endpoint n the drop between consecutive scaled spacings
    is a count bounded by n. Descend by a full spacing at a time. -/
theorem bsp_slope (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (de : IntrinsicSum Q d e b)
    (hn : rc_count Q e o n)
    (old : BKAt Q e o (BAOnes Q e) n d x) (next : BKAt Q e o (BAOnes Q e) n b y)
    (dx : am_mul Q e o d x u) (by' : am_mul Q e o b y v) :
    ∃ r, rc_count Q e o r ∧ Within Q e o r n ∧ IntrinsicSum Q v r u := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hb := rc_succ hd de
  have nb := roc_live w hd de
  refine row_count_descent w (fun n => ∀ x y u v,
    BKAt Q e o (BAOnes Q e) n d x → BKAt Q e o (BAOnes Q e) n b y →
    am_mul Q e o d x u → am_mul Q e o b y v →
    ∃ r, rc_count Q e o r ∧ Within Q e o r n ∧ IntrinsicSum Q v r u)
      ?_ hn x y u v old next dx by'
  intro n hn ih x y u v old next dx by'
  have step : ∀ a, rc_count Q e o a → IntrinsicSum Q a d n →
      ∃ r, rc_count Q e o r ∧ Within Q e o r n ∧ IntrinsicSum Q v r u := by
    intro a ha ad
    have supply := bk_at_data w (ba_ones w) ha
    obtain ⟨A,first⟩ := supply.1 d hd nd
    obtain ⟨B,second⟩ := supply.1 b hb nb
    obtain ⟨U,dA,_⟩ := am_total w (cd_axis w hd) A
    obtain ⟨V,bB,_⟩ := am_total w (cd_axis w hb) B
    obtain ⟨j,hj,⟨c,hc,jc⟩,gap⟩ := ih a ha ⟨d,hd,nd,ad⟩ A B U V first second dA bB
    obtain ⟨g,z,hg,⟨k,hk,gk⟩,vg,zj⟩ :=
      bsp_advance w hd nd de ha ad first second dA bB gap old next dx by'
    obtain ⟨r,gj⟩ := plus g j
    obtain ⟨s,kc⟩ := plus k c
    exact ⟨r,count_add w hg hj gj,⟨s,count_add w hk hc kc,
      bp_grid w gk jc (an_swap w ad) gj kc⟩,az_rotate w vg gj zj⟩
  obtain ⟨a,ha,da|na⟩ := rc_distance w hd hn
  · exact step a ha (an_swap w da)
  rcases hs_row_cases w a o with ao|nz
  · exact step o (rc_null am_refl) (an_swap w ((rc_add_zero w am_refl).mpr
      (am_rev ((rc_add_zero w ao).mp na))))
  obtain ⟨c,ac⟩ := plus a e
  have xo := bsp_past w hd nd hn ⟨a,ha,nz,na⟩ old
  have yo := bsp_past w hb nb hn ⟨c,rc_succ ha ac,roc_live w ha ac,az_rotate w na ac de⟩ next
  have uo := (am_zero w dx).mpr (.inr xo)
  have vo := (am_zero w by').mpr (.inr yo)
  exact ⟨o,rc_null am_refl,⟨n,hn,((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1⟩,
    (rc_add_zero w am_refl).mpr (am_trans vo (am_rev uo))⟩

#print axioms bsp_past
#print axioms bsp_advance
#print axioms bsp_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
