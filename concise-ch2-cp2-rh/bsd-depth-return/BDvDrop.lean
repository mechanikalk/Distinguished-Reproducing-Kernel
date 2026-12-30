import BDvMixed
import BKrAcross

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

/-- If y gains at least one more square than the proposed decrease,
    and the full difference uses at most one square, the remainder
    really decreases by at least the proposed amount. -/
theorem bdv_cost (w : rw_marked Q e o f M D P)
    (xa : IntrinsicSum Q x a u) (yv : IntrinsicSum Q y v z)
    (ud : IntrinsicSum Q u d z) (ds : Within Q e o d s)
    (gs : IntrinsicSum Q g s l) (xl : IntrinsicSum Q x l b)
    (by' : Within Q e o b y) (vg : IntrinsicSum Q v g p) : Within Q e o p a := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,xd⟩ := plus x d
  obtain ⟨r,dg⟩ := plus d g
  obtain ⟨h,xr⟩ := plus x r
  obtain ⟨t,hv⟩ := plus h v
  have rl := bds_harmonic_add w ds (bo_inside w) dg (an_swap w gs)
  have hy := within_trans w (bds_harmonic_add w (bo_inside w) rl xr xl) by'
  have qp := az_rotate w (defect_assoc w xd dg xr) (an_swap w vg) hv
  exact bmo_loss_cancel w (an_swap w qp) (an_swap w (bp_swap w xa ud xd))
    (bds_harmonic_add w hy (bo_inside w) hv yv)

/-- Compare the unit and mixed indices left by removing every
    retained prime power. Choose the exclusion before the terminal
    fade, the precision, the desired decrease and the interval. -/
def BDvDrop (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∀ j H, BORepeat Q e o G j H →
    ∃ f, rc_count Q e o f ∧ ¬ SameRow Q f o ∧
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o f t →
    ∀ a b k, IntrinsicSum Q i j a → IntrinsicSum Q a e b → Smaller Q e o b k →
      BOFades Q e o (BUCoeff Q e o A B h) k →
    ∀ K' c l, rc_count Q e o K' → rc_count Q e o c → rc_count Q e o l →
      ∃ n q, rc_count Q e o n ∧ Smaller Q e o c n ∧ IntrinsicSum Q n l q ∧
      ∀ r, rc_count Q e o r → Within Q e o n r → Within Q e o r q →
        ∃ u v s g p, BCdRest Q e o t G r u ∧ BCdRest Q e o t (BODiv Q e o H) r v ∧
          am_mul Q e o r r s ∧ am_mul Q e o K' s g ∧ IntrinsicSum Q v g p ∧ Within Q e o p u

theorem bdv_drop (w : rw_marked Q e o f M D P)
    (across : BKrAcross Q e o) : BDvDrop Q e o := by
  intro A B h hA hB mask nh i G path j H walk
  obtain ⟨_,_,f',_,_,_,_,hf,nf,all⟩ := across A B h hA hB mask nh i G path j H walk
  refine ⟨f',hf,nf,?_⟩
  intro t ht nt ft a b k ia ab bk fade K' c l hK hc hl
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hj := (bo_layer w (bo_layer w (bu_reading w hA hB mask).1 path).2 walk).1
  have right := bo_more (bsp_join w path walk ia) ab
  have ib := within_trans w (show Within Q e o i a from ⟨j,hj,ia⟩) ⟨e,count_one w,ab⟩
  obtain ⟨m,km⟩ := plus K' e
  have hm := rc_succ hK km
  obtain ⟨d,hd,large⟩ := (all t ht nt ft).2 m hm
  obtain ⟨C,hC,after⟩ := bb_middle_after w hc hd
  obtain ⟨n,q,hn,Cn,nq,run⟩ := bdv_mixed w hA hB mask path right ib bk fade ht nt
    e C l (count_one w) (am_one_live w) hC hl
  obtain ⟨cC,dC,_⟩ := after C (bo_inside w)
  refine ⟨n,q,hn,bh_then w cC Cn,nq,?_⟩
  obtain ⟨i',hi',_,Ci⟩ := Cn
  intro r hr nr rq
  obtain ⟨x,y,u,v,X',Y',D',Z',s,col,last,old,new,xu,yv,change,ed,sq,box⟩ := run r hr nr rq
  have hs := count_mul w hr hr sq
  obtain ⟨g,_,ks⟩ := cd_mul w hK hs
  obtain ⟨b',_,ms⟩ := cd_mul w hm hs
  obtain ⟨p,vg⟩ := plus v g
  obtain ⟨z,xb⟩ := plus x b'
  have dr := within_trans w dC (within_trans w ⟨i',hi',Ci⟩ nr)
  have zy := large r x y s b' z hr dr col last sq ms xb
  have ds := bk_upper w (bo_box w (am_congr w ed am_one_left am_refl am_refl) box)
  exact ⟨u,v,s,g,p,old,new,sq,ks,vg,
    bdv_cost w xu yv change ds (ad_right w grp km ks am_one_left ms) xb zy vg⟩

#print axioms bdv_cost
#print axioms BDvDrop
#print axioms bdv_drop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
