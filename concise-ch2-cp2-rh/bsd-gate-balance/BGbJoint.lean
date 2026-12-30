import BGbList
import BGbReverse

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

/-- Under fading, one passing trial realizes all its marks. -/
theorem bgb_fit (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) j) (hk : rc_count Q e o k)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h) (wide : BCeWide Q e o r p)
    (trial : BCeTrial Q e o A B k C F) (inside : ∀ x y, F x y → BCeIn Q e o r x y) :
    (BGbAt Q e o A B i j m k p F G ↔ BVPick Q e o A B k C F) := by
  obtain ⟨l,_,_,split,exactly⟩ := bgb_list w hr ar br mask hp wide (bce_list trial inside)
  constructor
  · intro obs
    exact bce_restore trial (exactly.mp (bgb_local w ar br mask path ij eight fade hp ph split hk obs))
  · intro pick
    have kl := exactly.mpr (fun _ _ => bpo_member w (bv_forget w pick).2.1)
    obtain ⟨a,s,d,b,x,y,v,u,read,ae,dl,rest⟩ := bgb_true w ar br mask path ij eight fade hp ph split
    exact ⟨a,s,d,b,x,y,v,u,read,ae,(ag_rows w am_refl kl am_refl).mpr dl,rest⟩

/-- Even if the box, spans and list vary with the prime bound,
    success requires both properties. Choose k = j for the BSD diagonal. -/
theorem bgb_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) (hk : rc_count Q e o k) :
    (∀ t, rc_count Q e o t → ∃ p r C F, CountPrime Q e o p ∧ Smaller Q e o t p ∧
      ¬ CountDvd Q e o p h ∧ rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
      BCeWide Q e o r p ∧ BCeTrial Q e o A B k C F ∧ (∀ x y, F x y → BCeIn Q e o r x y) ∧
      BGbAt Q e o A B i j m k p F G) ↔
      BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) j := by
  constructor
  · intro tail
    have fade : BOFades Q e o (BUCoeff Q e o A B h) j := by
      refine bgb_reverse w hA hB mask nh path ij eight hk hk ?_
      intro t ht
      obtain ⟨p,r,C,F,hp,tp,ph,hr,ar,br,wide,trial,inside,obs⟩ := tail t ht
      obtain ⟨l,hl,lk,split,_⟩ := bgb_list w hr ar br mask hp wide (bce_list trial inside)
      exact ⟨p,hp,tp,ph,l,k,F,hl,lk,hk,bo_inside w,split,obs⟩
    obtain ⟨p,r,C,F,hp,_,ph,hr,ar,br,wide,trial,inside,obs⟩ := tail o (rc_null am_refl)
    have pick := (bgb_fit w hr ar br mask path ij eight fade hk hp ph wide trial inside).mp obs
    exact ⟨⟨C,(bv_forget w pick).1⟩,fade⟩
  · rintro ⟨⟨C,chain⟩,fade⟩ t ht
    obtain ⟨F,pick⟩ := bv_pick chain
    obtain ⟨r,hr,ar,br,inside⟩ := bce_cover w hA hB (bex_list (bv_forget w pick).2.1)
    have trial := bce_trial pick
    have hh := ((bu_mask w hA hB).2 h mask).1
    obtain ⟨p,hp,ph,wide,_,tp⟩ := bgb_region w hh nh hr (bv_keep hh nh) ht
    exact ⟨p,r,C,F,hp,tp,ph,hr,ar,br,wide,trial,inside,
      (bgb_fit w hr ar br mask path ij eight fade hk hp ph wide trial inside).mpr pick⟩

#print axioms bgb_fit
#print axioms bgb_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
