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

/-- A fixed bounded interval of guesses succeeds at unbounded primes
    exactly when the full test holds and the actual count is in the interval. -/
theorem bgb_range (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (prime : CountPrime Q e o n) (common : BCeTotal Q e o A B h n r l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m)
    (hb : rc_count Q e o b) :
    BGbRange Q e o A B h n r i j m a b G ↔
      BOFades Q e o (BUCoeff Q e o A B h) j ∧ Within Q e o a l ∧ Within Q e o l b := by
  constructor
  · intro tail
    have fade : BOFades Q e o (BUCoeff Q e o A B h) j := by
      refine bgb_reverse w (be_integer w ar) (be_integer w br) mask nh path ij eight common.1 hb ?_
      intro t ht
      obtain ⟨p,k,hp,ph,wide,tp,hk,_,kb,obs⟩ := tail t ht
      exact ⟨p,hp,tp,ph,l,k,_,common.1,bo_inside w,hk,kb,
        bgb_gate w hr ar br mask prime common hp ph wide,obs⟩
    obtain ⟨p,k,hp,ph,wide,_,hk,ak,kb,obs⟩ := tail o (rc_null am_refl)
    have kl := bgb_local w ar br mask path ij eight fade hp ph
      (bgb_gate w hr ar br mask prime common hp ph wide) hk obs
    exact ⟨fade,within_trans w ak ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr kl⟩,
      within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev kl)⟩ kb⟩
  · rintro ⟨fade,al,lb⟩ t ht
    have hh := ((bu_mask w (be_integer w ar) (be_integer w br)).2 h mask).1
    obtain ⟨p,hp,ph,wide,_,tp⟩ := bgb_region w hh nh hr (bv_keep hh nh) ht
    exact ⟨p,l,hp,ph,wide,tp,common.1,al,lb,
      bgb_true w ar br mask path ij eight fade hp ph
        (bgb_gate w hr ar br mask prime common hp ph wide)⟩

theorem bgb_tail (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (prime : CountPrime Q e o n) (common : BCeTotal Q e o A B h n r l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m)
    (hk : rc_count Q e o k) :
    BGbTail Q e o A B h n r i j m k G ↔
      BOFades Q e o (BUCoeff Q e o A B h) j ∧ SameRow Q k l := by
  constructor
  · intro tail
    have range : BGbRange Q e o A B h n r i j m k k G := by
      intro t ht
      obtain ⟨p,hp,ph,wide,tp,obs⟩ := tail t ht
      exact ⟨p,k,hp,ph,wide,tp,hk,bo_inside w,bo_inside w,obs⟩
    obtain ⟨fade,kl,lk⟩ := (bgb_range w hr ar br mask nh prime common path ij eight hk).mp range
    exact ⟨fade,count_bound_antisymm w kl lk⟩
  · rintro ⟨fade,kl⟩ t ht
    have hh := ((bu_mask w (be_integer w ar) (be_integer w br)).2 h mask).1
    obtain ⟨p,hp,ph,wide,_,tp⟩ := bgb_region w hh nh hr (bv_keep hh nh) ht
    obtain ⟨a,s,d,b,x,y,v,u,read,ae,dl,rest⟩ :=
      bgb_true w ar br mask path ij eight fade hp ph
        (bgb_gate w hr ar br mask prime common hp ph wide)
    exact ⟨p,hp,ph,wide,tp,a,s,d,b,x,y,v,u,read,ae,(ag_rows w am_refl kl am_refl).mpr dl,rest⟩

#print axioms bgb_range
#print axioms bgb_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
