import BZkFace
import BZkNow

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

/-- Keep the original seeds and the requested position fixed. The box
    can change after seeing each square. No point or span test occurs. -/
def BZkTail (Q : X → X → Prop) (e o A B h i j m : X) (G : X → X → Prop)
    (C : X → Prop) (z : X) : Prop :=
  ∀ t, rc_count Q e o t → ∃ p, CountPrime Q e o p ∧ Smaller Q e o t p ∧
    ¬ CountDvd Q e o p h ∧
    ∃ g q v b, rc_count Q e o g ∧ IntrinsicSum Q g e p ∧
      rpow_at Q e o g i q ∧ rpow_at Q e o p j v ∧ rc_count Q e o b ∧
      ∀ x n, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o b x →
        am_mul Q e o x x n → ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
          BCeWide Q e o r p ∧ BZkRead Q e o r C (BZkMark Q e o A B m q v p n G) z

/-- A single late success suffices for the position. The entire tail
    supplies the signed growth estimate. -/
theorem bzk_reverse (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) (tail : BZkTail Q e o A B h i j m G C z) :
    BZkBox Q e o A B C z ∧ BOFades Q e o (BUCoeff Q e o A B h) j := by
  constructor
  · obtain ⟨p,hp,_,_,g,q,v,b,hf,fe,fy,pv,hb,late⟩ := tail o (rc_null am_refl)
    obtain ⟨x,bx⟩ := (an_group w).reversible.toProbeSum.total b e
    have hx := rc_succ hb bx
    have nx := roc_live w hb bx
    obtain ⟨n,hn,xx⟩ := cd_mul w hx hx
    obtain ⟨r,hr,ar,br,wide,read⟩ := late x n hx nx ⟨e,count_one w,bx⟩ xx
    exact ⟨r,hr,ar,br,((bzk_face w hr ar br mask path ij eight hp wide hf fe fy pv hn
      (aq_live w xx nx nx)).mp read).1⟩
  refine bsq_reverse w hA hB mask nh path ij eight (count_one w) ?_
  intro t ht
  obtain ⟨p,hp,tp,ph,g,q,v,b,hf,fe,fy,pv,hb,late⟩ := tail t ht
  refine ⟨p,hp,tp,ph,g,q,v,b,hf,fe,fy,pv,hb,?_⟩
  intro x n hx nx bx xx
  obtain ⟨r,hr,ar,br,wide,read⟩ := late x n hx nx bx xx
  obtain ⟨a,d,_,ad,_,_,s,_,obs,_⟩ := bzk_seed read
  obtain ⟨l,hl,le',split,_⟩ := bgb_list w hr ar br mask hp wide (bzk_one w ad)
  exact ⟨l,_,s,hl,le',split,obs⟩

/-- The eventual observation is exactly the immediate recovery together
    with fading of the next layer of the same row. -/
theorem bzk_tail (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) :
    BZkTail Q e o A B h i j m G C z ↔
      BZkNow Q e o A B h i G C z ∧ BOFades Q e o (BUCoeff Q e o A B h) j := by
  constructor
  · intro tail
    obtain ⟨box,fade⟩ := bzk_reverse w hA hB mask nh path ij eight tail
    exact ⟨(bzk_now w mask nh path).mpr box,fade⟩
  rintro ⟨now,fade⟩ t ht
  obtain ⟨r,hr,ar,br,read⟩ := (bzk_now w mask nh path).mp now
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨p,hp,ph,wide,_,tp⟩ := bgb_region w hh nh hr (bv_keep hh nh) ht
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨g,hf,fe⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨q,fy,_⟩ := bmo_pow w hf hi
  obtain ⟨v,pv,_⟩ := bmo_pow w hp.1 (rc_succ hi ij)
  obtain ⟨b,hb,late⟩ := (bsq_exact w hA hB mask nh path ij eight).mp fade
    p g q v hp ph hf fe fy pv
  refine ⟨p,hp,tp,ph,g,q,v,b,hf,fe,fy,pv,hb,?_⟩
  intro x n hx nx bx xx
  exact ⟨r,hr,ar,br,wide,(bzk_face w hr ar br mask path ij eight hp wide hf fe fy pv
    (count_mul w hx hx xx) (aq_live w xx nx nx)).mpr ⟨read,late x n hx nx bx xx⟩⟩

#print axioms BZkTail
#print axioms bzk_reverse
#print axioms bzk_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
