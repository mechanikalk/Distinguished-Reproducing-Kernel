import BJtFixed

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

/-- No independence or fading hypothesis. Uniform through v m whenever
    the length j buys a factor m, for every representative v of the meet. -/
theorem bjt_band (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (gap : BMvGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ m, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o b m →
      (∃ j u v x y a, BIcProduct Q e o t j u ∧ BJtMeet Q e o (BUCoeff Q e o A B h) u v ∧
        rpow_at Q e o d j x ∧ rpow_at Q e o s j y ∧ am_mul Q e o x m a ∧ Within Q e o a y) ∧
      ∀ j u v x y a c H n z, BIcProduct Q e o t j u → BJtMeet Q e o (BUCoeff Q e o A B h) u v →
        rpow_at Q e o d j x → rpow_at Q e o s j y → am_mul Q e o x m a → Within Q e o a y →
        am_mul Q e o v m c →
        BORepeat Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) i H →
        rc_count Q e o n → Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o k e n z := by
  have data := (bu_reading w hA hB mask).1
  obtain ⟨b,hb,early⟩ := bic_start w (bo_layer w data path).2 (bcv_first w hA hB mask nh path) k hk nk
  refine ⟨b,hb,?_⟩
  intro m hm nm bm
  obtain ⟨j,x,y,a,hj,dx,sy,xm,le⟩ := bic_power w hd nd ds hm
  obtain ⟨u,prod⟩ := bic_supply w ht nt hj
  obtain ⟨v,meet,_⟩ := bjt_induct w hA hB mask hd ds gap prod
  refine ⟨⟨j,u,v,x,y,a,prod,meet,dx,sy,xm,le⟩,?_⟩
  intro l u v x y a c H n z pr least dx sy xm le vm more hn nc read
  have out := (bo_layer w (bfs_keep w data (bic_test w least.1)) more).2
  have hy := bmo_count w (rc_succ hd ds) sy
  have ny := bmo_live w (roc_live w hd ds) sy
  obtain ⟨K',_,yk⟩ := cd_mul w hy hk
  have bound := (bjt_fixed w hA hB mask hd ds gap pr least).2 i G path k m m hk hm hm
    (fun i z hi => early m i z hm bm hi) y x K' a c H n z sy dx yk xm vm more hn nc read
  exact be_reduce w hy ny hk (count_one w) hn (bo_signed w (bo_sum_data w out) read)
    yk (am_one_right w (cd_axis w hy)) (be_more w hn le bound)

#print axioms bjt_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
