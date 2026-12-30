import BMvBase
import BMvDelta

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

/-- At each endpoint the effect of any allowed omission is bounded
    by a fixed fraction of the earlier square bound. No bound on
    either whole total at the current endpoint is used. -/
theorem bmv_change (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (sk : am_mul Q e o s k j) (dr : am_mul Q e o d r l)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (earlier : ∀ m u, rc_count Q e o m → Smaller Q e o m n →
      BOTotal Q e o G m u → BEBox Q e o k r m u)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t)
    (ph : am_mul Q e o p h g) (right : BORepeat Q e o (BUCoeff Q e o A B g) i H)
    (orig : BOTotal Q e o G n x) (obs : BOTotal Q e o H n y)
    (yz : IntrinsicSum Q y z x) : BEBox Q e o j l n z := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨keep,rate⟩ := gap p hp pt
  obtain ⟨a,pa,ha,_,out,rel⟩ := bmv_filter w hA hB mask path hp keep ph right
  obtain ⟨c,v,u,f₁,hc,box,ce,sv,dp,save⟩ := rate a pa
  exact bmv_delta w data out hp ha rel hd de hc box ce sv dp save
    hk hr sk dr hn nn earlier orig obs yz

/-- One successful omission at the current endpoint preserves any
    positive integral radius that covers the preceding endpoints. -/
theorem bmv_hold (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (sk : am_mul Q e o s k j) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (earlier : ∀ m u, rc_count Q e o m → Smaller Q e o m n →
      BOTotal Q e o G m u → BEBox Q e o k r m u)
    (pick : BMvPick Q e o A B h i t b j n)
    (orig : BOTotal Q e o G n x) : BEBox Q e o k r n x := by
  obtain ⟨p,g,H,y,hp,pt,_,ph,right,obs,small⟩ := pick
  have grp := an_group w
  obtain ⟨z,yz⟩ := grp.reversible.onto y x
  obtain ⟨l,hl,dr⟩ := cd_mul w hd hr
  have diff := bmv_change w hA hB mask path hd de gap hk hr sk dr hn nn earlier
    hp pt ph right orig obs yz
  have hs := rc_succ hd de
  obtain ⟨m,_,sr⟩ := cd_mul w hs hr
  have got := be_add w (count_mul w hs hk sk) hr hl
    (be_more w hn (be_pos w hr nr) small) diff yz (an_swap w (ad_right w grp de dr am_one_left sr))
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  exact be_reduce w hs (roc_live w hd de) hk hr hn (bo_signed w (bo_sum_data w data) orig) sk sr got

#print axioms bmv_change
#print axioms bmv_hold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
