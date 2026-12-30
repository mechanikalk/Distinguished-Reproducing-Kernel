import BLoLimit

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
variable {E₀ : X → Prop}


/-- All positions, the line parameters and the box are held fixed.
    Only the threshold on the square roots can depend on the prime. -/
def BLoTail (Q : X → X → Prop) (e o A B h i j r m : X)
    (G : X → X → Prop) (a b x y z : X) : Prop :=
  ∀ t, rc_count Q e o t → ∃ p, CountPrime Q e o p ∧ Smaller Q e o t p ∧
    ¬ CountDvd Q e o p h ∧ BCeWide Q e o r p ∧
    ∃ g q v c, rc_count Q e o g ∧ IntrinsicSum Q g e p ∧
      rpow_at Q e o g i q ∧ rpow_at Q e o p j v ∧ rc_count Q e o c ∧
      ∀ d n, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o c d →
        am_mul Q e o d d n → BLoLine Q e o A B r m q v p n G a b x y z

/-- The reverse implication uses only the first deletion, without
    assuming that any of the three proposals is a point. -/
theorem blo_reverse (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j) (eight : BGbEight Q e m)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (tail : BLoTail Q e o A B h i j r m G a b x y z) :
    BOFades Q e o (BUCoeff Q e o A B h) j := by
  refine bsq_reverse w hA hB mask nh path ij eight (count_one w) ?_
  intro t ht
  obtain ⟨p,hp,tp,ph,wide,g,q,v,c,hf,fe,fy,pv,hc,late⟩ := tail t ht
  refine ⟨p,hp,tp,ph,g,q,v,c,hf,fe,fy,pv,hc,?_⟩
  intro d n hd nd cd dd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,l,pair,_,_,_,pass,_⟩,_⟩ := late d n hd nd cd dd
  obtain ⟨k,hk,ke,split,_⟩ := bgb_list w hr ar br mask hp wide (bzk_one w pair)
  exact ⟨k,_,l,hk,ke,split,pass⟩

theorem blo_tail (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j) (eight : BGbEight Q e m)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hs : rc_count Q e o s) (room : BLoRoom Q e o r s)
    (ab : BCeIn Q e o r a b) (triple : BZkOn Q e o r (BUPoint Q e o A B) a b x ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b y ∧
    BZkOn Q e o r (BUPoint Q e o A B) a b z ∧
    ∃ u t, IntrinsicSum Q x y u ∧ IntrinsicSum Q u z t ∧ am_mul Q e o a a t) :
    BOFades Q e o (BUCoeff Q e o A B h) j ↔ BLoTail Q e o A B h i j r m G a b x y z := by
  refine ⟨?_,blo_reverse w hA hB mask nh path ij eight hr ar br⟩
  intro fade t ht
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨p,hp,ph,wide,ws,tp⟩ := bgb_region w hh nh hr (bce_wide w hs) ht
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨g,hf,fe⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨q,fy,_⟩ := bmo_pow w hf hi
  obtain ⟨v,pv,_⟩ := bmo_pow w hp.1 (rc_succ hi ij)
  obtain ⟨c,hc,late⟩ := (bsq_exact w hA hB mask nh path ij eight).mp fade
    p g q v hp ph hf fe fy pv
  refine ⟨p,hp,tp,ph,wide,g,q,v,c,hf,fe,fy,pv,hc,?_⟩
  intro d n hd nd cd dd
  exact (blo_exact w hr ar br mask path ij eight hp wide hf fe fy pv
    (count_mul w hd hd dd) (aq_live w dd nd nd) hs room ws ab).mpr
      ⟨late d n hd nd cd dd,triple⟩

#print axioms BLoTail
#print axioms blo_reverse
#print axioms blo_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
