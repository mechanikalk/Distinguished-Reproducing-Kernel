import BSqRank
import BSqReverse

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

/-- The span and the list may both vary with the square. In the
    forward direction one pass recovers a chain only after fading
    has been proved from the numerical readings at unbounded primes. -/
theorem bsq_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) (hk : rc_count Q e o k) :
    (∀ t, rc_count Q e o t → ∃ p, CountPrime Q e o p ∧ Smaller Q e o t p ∧
      ¬ CountDvd Q e o p h ∧ BSqTrials Q e o A B i j m k p G) ↔
      BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) j := by
  constructor
  · intro tail
    have fade : BOFades Q e o (BUCoeff Q e o A B h) j := by
      refine bsq_reverse w hA hB mask nh path ij eight hk ?_
      intro t ht
      obtain ⟨p,hp,tp,ph,g,q,v,b,hf,fe,fy,pv,hb,late⟩ := tail t ht
      refine ⟨p,hp,tp,ph,g,q,v,b,hf,fe,fy,pv,hb,?_⟩
      intro x n hx nx bx xx
      obtain ⟨r,C,F,s,hr,ar,br,wide,trial,inside,obs⟩ := late x n hx nx bx xx
      obtain ⟨l,hl,lk,split,_⟩ := bgb_list w hr ar br mask hp wide (bce_list trial inside)
      exact ⟨l,F,s,hl,lk,split,obs⟩
    obtain ⟨p,hp,_,ph,obs⟩ := tail o (rc_null am_refl)
    exact ⟨bsq_rank w hA hB mask nh path ij eight hk (bo_inside w) fade hp ph obs,fade⟩
  · rintro ⟨⟨C,chain⟩,fade⟩ t ht
    obtain ⟨F,pick⟩ := bv_pick chain
    obtain ⟨r,hr,ar,br,inside⟩ := bce_cover w hA hB (bex_list (bv_forget w pick).2.1)
    have trial := bce_trial pick
    have hh := ((bu_mask w hA hB).2 h mask).1
    obtain ⟨p,hp,ph,wide,_,tp⟩ := bgb_region w hh nh hr (bv_keep hh nh) ht
    obtain ⟨a,s,d,l,g,q,v,u,read,ae,dk,hf,fe,fy,pv,bq,b,hb,late⟩ :=
      (bgb_fit w hr ar br mask path ij eight fade hk hp ph wide trial inside).mpr pick
    refine ⟨p,hp,tp,ph,g,q,v,b,hf,fe,fy,pv,hb,?_⟩
    intro x n hx nx bx xx
    have bn := within_trans w bx (count_square_bound w hx xx)
    exact ⟨r,C,F,s,hr,ar,br,wide,trial,inside,a,d,l,u,read,ae,dk,bq,fun _ _ _ _ _ _ =>
      late n _ _ _ _ _ _ (count_mul w hx hx xx) (aq_live w xx nx nx) bn⟩

#print axioms bsq_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
