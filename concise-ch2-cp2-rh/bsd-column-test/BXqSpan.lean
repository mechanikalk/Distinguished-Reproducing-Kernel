import BXqJoint
import BXwRank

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A negative column survives each finite exclusion. This test
    has no depth parameter. -/
def BXqSupply (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ BSpRed Q e o F p

/-- Fix the centers before the old box, depth and exclusion. The
    extension for every marking and the pair of negative jumps
    must occur on this one grid. -/
def BXqSpan (Q : X → X → Prop) (e o A B h d : X) (C : X → Prop) (x : X) : Prop :=
  ¬ C x ∧ ∀ y, BUSpan Q e o A B C x y → ¬ C y →
    ∀ k, rc_count Q e o k → ∃ I, BVList Q e o A B k I ∧ BPoOrder Q e o A B C I ∧
      ∀ s E t, rc_count Q e o s → rc_count Q e o E → rc_count Q e o t → ¬ SameRow Q t o →
        ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ BXwGrid Q e o A B h d k s p y C I ∧
          BXqGrid Q e o A B h p ∧ BXqLink Q e o (BUCoeff Q e o A B h) E p ∧
          BLjPair Q e o (BUCoeff Q e o A B h) E p

theorem bxq_inside (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (room : BXwRoom Q e o A B h d C x)
    (sign : BXqSupply Q e o (BUCoeff Q e o A B h)) :
    BXqSpan Q e o A B h d C x := by
  refine ⟨room.1,?_⟩
  intro y xy cy k hk
  obtain ⟨I,list,order,out⟩ := room.2 y xy cy k hk
  refine ⟨I,list,order,?_⟩
  intro s E t hs hE ht nt
  obtain ⟨b,hb,nb,all⟩ := bv_join w (bv_keep ht nt)
    (bv_join w (out s hs) (bxq_link w hA hB mask nh hE))
  obtain ⟨p,hp,pb,red⟩ := sign b hb nb
  obtain ⟨pt,old,_,grid,link⟩ := all p hp pb
  exact ⟨p,hp,pt,old,grid,link,link.1.mp red⟩

/-- At the original challenger take just one center and the empty
    marking. The same test supplies a strict drop and signs past
    any exclusion. -/
theorem bxq_out (w : rw_marked Q e o f M D P)
    (mask : BUMask Q e o A B h) (two : IntrinsicSum Q e e d)
    (test : BXqSpan Q e o A B h d C x) :
    BXwOne Q e o A B h d o (BUCoeff Q e o A B h) C x ∧
      BXqSupply Q e o (BUCoeff Q e o A B h) := by
  have path : BORepeat Q e o (BUCoeff Q e o A B h) o (BUCoeff Q e o A B h) :=
    bo_begin am_refl
  have zero : rc_count Q e o o := rc_null am_refl
  constructor
  · refine ⟨test.1,?_⟩
    intro y xy cy
    obtain ⟨_,_,_,out⟩ := test.2 y xy cy e (count_one w)
    obtain ⟨p,hp,_,⟨ph,r,_,top,_,_,_,all⟩,_⟩ :=
      out o o e zero zero (count_one w) (am_one_live w)
    have empty : BCuList Q e o A B o (fun _ _ => False) := bcu_empty am_refl
    have start := bxw_read w top.1 top.2.1.1 top.2.1.2.1 mask hp ph top.2.1.2.2
      empty (fun _ _ bad => bad.elim) path
    have one : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
    obtain ⟨b,V,bd,_,⟨_,gate,read⟩,_⟩ :=
      all o _ path o (fun _ _ => False) (fun _ _ bad => bad.elim) start d e d two one
        (am_one_right w (cd_axis w (rc_succ (count_one w) two)))
    have eb := rc_injective w two bd am_refl
    refine ⟨p,r,V,b,hp,ph,top,?_,fun bo => am_one_live w (am_trans eb bo),read o _ path⟩
    intro z t hit
    obtain ⟨mark,ok⟩ := gate z t hit
    exact ⟨mark,fun pt => (ok pt).resolve_left (fun ⟨_,_,bad,_⟩ => bad)⟩
  intro t ht nt
  obtain ⟨_,_,_,out⟩ := test.2 x bu_seed test.1 e (count_one w)
  obtain ⟨p,hp,pt,_,_,link,pair⟩ := out o o t zero zero ht nt
  exact ⟨p,hp,pt,link.1.mpr pair⟩

#print axioms BXqSupply
#print axioms BXqSpan
#print axioms bxq_inside
#print axioms bxq_out
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
