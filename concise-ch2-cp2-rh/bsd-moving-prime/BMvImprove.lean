import BMvBase
import BMvRoom
import BMvTight
import BMvMixed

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Halve the saving to cover the shorter of the two earlier scans.
    One cutoff then reduces the radius for every eligible prime. -/
theorem bmv_improve (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t)
    (some : BMvSome Q e o A B h i t)
    (ss : IntrinsicSum Q s s j) (hl : rc_count Q e o l) (le : IntrinsicSum Q l e j)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hm : rc_count Q e o m) (jm : Within Q e o j m)
    (me : IntrinsicSum Q m e r) (old : BEAfter Q e o G k r) : BEAfter Q e o G k m := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have hj := rc_succ hl le
  have hr := rc_succ hm me
  obtain ⟨q,hq,jk⟩ := cd_mul w hj hk
  obtain ⟨b,hb,near⟩ := bmv_mixed w data hk hr old hj
  obtain ⟨w₁,hw,late⟩ := some q hq (aq_live w jk (roc_live w hl le) nk) b hb
  refine ⟨w₁,hw,?_⟩
  intro n x hn nn wn orig
  obtain ⟨p,g,H,u,hp,pt,pb,ph,right,obs,small⟩ := late n hn nn wn
  obtain ⟨keep,rate⟩ := gap p hp pt
  obtain ⟨a,pa,ha,_,out,rel⟩ := bmv_filter w hA hB mask path hp keep ph right
  obtain ⟨c,v,x₁,y₁,hc,box,ce,sv,dp,save⟩ := rate a pa
  have stride := bk_stride w data hp.1 hp.2.1
  obtain ⟨y,f1⟩ := (bo_sum_data w (bo_sum_data w stride)).1 n hn nn
  obtain ⟨z,f2⟩ := (bo_sum_data w (bo_sum_data w (bk_stride w stride hp.1 hp.2.1))).1 n hn nn
  obtain ⟨k₁,hk₁,pk⟩ := cd_mul w hp.1 hk
  obtain ⟨m₁,_,pk₁⟩ := cd_mul w hp.1 hk₁
  obtain ⟨first,o₁,d₁,r₁,ho,jo,op,or',second⟩ := near p n k₁ m₁ y z hp hn nn pk pk₁ pb f1 f2
  obtain ⟨a₁,co⟩ := (an_group w).reversible.toProbeSum.total c o₁
  obtain ⟨_,_,_,ae,jv,lp,new⟩ := bmv_room w hp.1 hd de ss le hc ce sv dp save ho jo op co
  have eq := be_total w data out hp.1 hp.2.1 ha rel hn nn orig f1 f2 obs
  exact bmv_tight w hp.1 hp.2.1 hl le (count_add w hc ho co) ae jv lp new box hc ho co
    hr (roc_live w hm me) hm jm (.inr me) hk jk pk pk₁ hn
    (bo_signed w (bo_sum_data w data) orig) eq small first or' second

#print axioms bmv_improve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
