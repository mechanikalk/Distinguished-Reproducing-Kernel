import BSxSample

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

/-- At each precision, demand one pair for the whole interval and
    one wide observation satisfying the bound at each ordinate.
    The layer supplying the two positions also supplies the stride. -/
def BSxSmall (Q : X → X → Prop) (e o A B h j : X) (C : X → Prop)
    (F G H : X → X → Prop) (u y : X) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ b, rc_count Q e o b ∧ ∀ m t, rc_count Q e o m → rc_count Q e o t →
      ∃ x a z, BSxPair Q e o A B h j C F G H u y x a ∧ IntrinsicSum Q a z o ∧
        ∀ c, rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c → Within Q e o c m →
          ∃ p v n d r s q g f, ¬ Within Q e o p t ∧
            BPtMark Q e o A B h (BVInsert Q F u y) H x a z c p v n d d ∧
            am_mul Q e o j d r ∧ Within Q e o p r ∧ BKAt Q e o H n p s ∧
            am_mul Q e o d s q ∧ am_mul Q e o k q g ∧ am_mul Q e o n n f ∧ Box Q e o g f

/-- Even one successful interval supplies the exclusion of the
    old span. The growth implication needs no premise on a chain. -/
theorem bsx_force (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (next : BORepeat Q e o (BUCoeff Q e o A B h) l H)
    (test : BSxSmall Q e o A B h j C F G H u y) :
    BSxKeep Q e o A B h j C F G H u y ∧ BOFades Q e o (BUCoeff Q e o A B h) l := by
  constructor
  · obtain ⟨b,hb,all⟩ := test j prime.1 prime.2.1
    obtain ⟨_,_,_,pair,_⟩ := all b b hb hb
    have keep := pair.2.2.1
    exact ⟨keep.1,fun a z ca => keep.2 a z (bu_old ca)⟩
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src next).2
  have small := bcv_first w hA hB mask nh next
  apply (bo_replace w src src (fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl) next
    (show SameRow Q l l from am_refl)).mpr
  apply bpt_one (A:=A) (B:=B) (h:=h) (F:=BVInsert Q F u y) (G:=H)
    w data small prime.1 prime.2.1
  intro k hk nk
  obtain ⟨b,hb,all⟩ := test k hk nk
  refine ⟨b,hb,?_⟩
  intro c hc nc bc
  obtain ⟨_,_,_,_,_,each⟩ := all c c hc hc
  obtain ⟨p,v,n,d,r,s,q,g,t,_,mark,rest⟩ := each c hc nc bc (bo_inside w)
  exact ⟨p,v,n,d,r,s,q,g,t,mark.1,rest⟩

/-- If u is free over C, testing only the actual comparisons
    from C[u] after marking u suffices for the full next row. -/
theorem bsx_growth (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (il : IntrinsicSum Q i e l)
    (next : BORepeat Q e o (BUCoeff Q e o A B h) l H)
    (list : BVList Q e o A B i F) (old : BUClosed Q e o A B C)
    (seen : BPtSeen Q e o A B h j F G u y) (free : BUFree Q e o A B C u) :
    BOFades Q e o (BUCoeff Q e o A B h) l ↔ BSxSmall Q e o A B h j C F G H u y := by
  refine ⟨?_,fun test => (bsx_force w prime hA hB mask nh next test).2⟩
  intro fades k hk nk
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src next).2
  have thin := (bo_replace w src src (fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl) next
    (show SameRow Q l l from am_refl)).mp fades
  obtain ⟨b,hb,bound⟩ := bpt_all w data (bcv_first w hA hB mask nh next) thin hk nk
  obtain ⟨a,ha,all⟩ := bsx_sample w two prime hA hB mask nh path il next list old seen free
  obtain ⟨g,hg,both⟩ := bb_middle_after w hb ha
  refine ⟨g,hg,?_⟩
  intro m t hm ht
  obtain ⟨x,v,z,pair,vz,each⟩ := all m t hm ht
  refine ⟨x,v,z,pair,vz,?_⟩
  intro c hc nc gc cm
  obtain ⟨bc,ac,_⟩ := both c gc
  obtain ⟨p,a',n,d,r,pt,mark,jd,pr⟩ := each c hc nc ac cm
  have gap := mark.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,left,_⟩ := id gap
  obtain ⟨hp,_,hn,_⟩ := left
  obtain ⟨s,obs⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
  obtain ⟨q,ds,_⟩ := am_total w (cd_axis w gap.1) s
  obtain ⟨r',kq,_⟩ := am_total w (cd_axis w hk) q
  obtain ⟨f',_,nn⟩ := cd_mul w hn hn
  exact ⟨p,a',n,d,r,s,q,r',f',pt,mark,jd,pr,obs,ds,kq,nn,
    bound A B h _ H c p a' n d s q r' f' hc nc bc gap obs ds kq nn⟩

#print axioms BSxSmall
#print axioms bsx_force
#print axioms bsx_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
