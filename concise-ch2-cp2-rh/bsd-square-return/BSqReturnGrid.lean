import BSqFace
import BSqEarlier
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

/-- Even on an earlier pass there are arbitrarily late squares
    resolving all list lengths, boxes and positions at once. -/
theorem bsq_recur (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m)
    (jl : Within Q e o j l) (fade : BOFades Q e o (BUCoeff Q e o A B h) l)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (hf : rc_count Q e o g) (fe : IntrinsicSum Q g e p)
    (fy : rpow_at Q e o g i q) (pv : rpow_at Q e o p j v) :
    ∀ c, rc_count Q e o c → ∃ x n, rc_count Q e o x ∧ ¬ SameRow Q x o ∧
      Within Q e o c x ∧ am_mul Q e o x x n ∧ BSqFace Q e o A B m q v p n G := by
  intro c hc
  obtain ⟨N,grid,hN,_⟩ := bu_count w hA hB hp
  obtain ⟨u,_,Nq⟩ := cd_mul w hN (bmo_count w hf fy)
  obtain ⟨x,n,hx,nx,cx,xx,pass⟩ :=
    bsq_earlier w hA hB mask nh path ij jl fade eight hp ph hf fe fy pv grid Nq c hc
  exact ⟨x,n,hx,nx,cx,xx,bsq_face w mask path ij eight hp hf fe fy pv grid Nq
    (count_mul w hx hx xx) (aq_live w xx nx nx) pass⟩

/-- At this pass, requiring the same recovery on every late square
    for each retained prime gives the full original growth condition. -/
theorem bsq_exact (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) :
    BOFades Q e o (BUCoeff Q e o A B h) j ↔
    ∀ p g q v, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      rc_count Q e o g → IntrinsicSum Q g e p → rpow_at Q e o g i q → rpow_at Q e o p j v →
      ∃ b, rc_count Q e o b ∧ ∀ x n, rc_count Q e o x → ¬ SameRow Q x o →
        Within Q e o b x → am_mul Q e o x x n → BSqFace Q e o A B m q v p n G := by
  constructor
  · intro fade p g q v hp ph hf fe fy pv
    obtain ⟨N,grid,hN,_⟩ := bu_count w hA hB hp
    obtain ⟨_,_,_,_,scan,ce⟩ := id grid
    have nN := roc_live w (count_read_counts w scan).2.1 ce
    obtain ⟨u,_,Nq⟩ := cd_mul w hN (bmo_count w hf fy)
    obtain ⟨b,hb,late⟩ := bgb_observe w hA hB mask path ij eight fade hp ph hf fe pv fy hN nN grid Nq
    refine ⟨b,hb,?_⟩
    intro x n hx nx bx xx
    have hn := count_mul w hx hx xx
    have nn := aq_live w xx nx nx
    exact bsq_face w mask path ij eight hp hf fe fy pv grid Nq hn nn
      (fun a t y z r s => late n a t y z r s hn nn (within_trans w bx (count_square_bound w hx xx)))
  · intro all
    have ho : rc_count Q e o o := rc_null am_refl
    have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
    obtain ⟨r,hr,ar,br,_⟩ := bce_cover w hA hB (bcu_empty (s := o) am_refl)
    have hh := ((bu_mask w hA hB).2 h mask).1
    refine bsq_reverse w hA hB mask nh path ij eight ho ?_
    intro t ht
    obtain ⟨p,hp,ph,wide,_,tp⟩ := bgb_region w hh nh hr (bv_keep hh nh) ht
    obtain ⟨g,hf,fe⟩ := (rc_cases hp.1).resolve_left hp.2.1
    obtain ⟨q,fy,_⟩ := bmo_pow w hf hi
    obtain ⟨v,pv,_⟩ := bmo_pow w hp.1 (rc_succ hi ij)
    obtain ⟨b,hb,late⟩ := all p g q v hp ph hf fe fy pv
    have nil : BCeList Q e o r o (fun _ _ => False) := fun _ start _ => start o am_refl
    obtain ⟨l,hl,lo,split,_⟩ := bgb_list w hr ar br mask hp wide nil
    refine ⟨p,hp,tp,ph,g,q,v,b,hf,fe,fy,pv,hb,?_⟩
    intro x n hx nx bx xx
    obtain ⟨s,obs⟩ := (late x n hx nx bx xx r hr ar br wide o _ ho nil).2.1.mpr
      (fun _ _ bad => bad.elim)
    exact ⟨l,_,s,hl,lo,split,obs⟩

#print axioms bsq_recur
#print axioms bsq_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
