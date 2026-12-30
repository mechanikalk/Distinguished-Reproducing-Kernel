import BVuDirect
import BPtSingle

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

/-- The comparison only uses the list and its size. Once the
    proper row and its weights are fixed, the same excluded primes
    suffice for all full passes. -/
theorem bvu_list (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e q) (prime : CountPrime Q e o q)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BInStack Q e o (BUCoeff Q e o A B h) i G)
    (rows : BVuRows Q e o q i (BUCoeff Q e o A B h) G W)
    (list : BCuList Q e o A B d V) (dr : IntrinsicSum Q d e r) (pow : rpow_at Q e o q i r) :
    BVOutside Q e o (fun p => BSzGrid Q e o A B h i r V W G p ∧
      ∀ j H, BORepeat Q e o G j H → BVuJump Q e o i j r (BUCoeff Q e o A B h) H p) := by
  obtain ⟨_,ee,_,div⟩ := ((bu_mask w hA hB).2 h mask).2.1
  have qh := cd_move w div ((an_group w).single ee two) am_refl
  obtain ⟨_,g,_,_,_,hg,ng,all,_⟩ := bcu_output w hA hB mask nh list dr
  refine ⟨g,hg,ng,?_⟩
  intro p hp pg
  have grid := all p hp pg
  have diff : ¬ SameRow Q q p := fun qp => grid.1 (cd_move w qh qp am_refl)
  exact ⟨bsz_grid w two prime hA hB mask path rows.1 pow hp grid,
    fun j H walk => ((rows.2 j H walk).2 r pow).1 p hp diff⟩

/-- Keep the earlier positional measurements, the stopped-weight
    grid and all subsequent jumps at the same primes and on the
    very same list. There is no successive span condition here. -/
def BVuTest (Q : X → X → Prop) (e o A B h j i l : X) (H U W : X → X → Prop) : Prop :=
    ∃ F V s t r G, BVList Q e o A B l F ∧
      BCuList Q e o A B s V ∧ IntrinsicSum Q s e t ∧ rpow_at Q e o j l t ∧
      (∀ x y, F x y → V x y) ∧
      (∀ x y, V x y →
        BPtSeen Q e o A B h j (fun _ _ => False) (BUCoeff Q e o A B h) x y ∧
        (BPtSeen Q e o A B h j F H x y ↔ BVFresh Q F x)) ∧
      rpow_at Q e o j i r ∧ IntrinsicSum Q r r t ∧
      BInStack Q e o (BUCoeff Q e o A B h) i G ∧
      BInRead Q e o j i l (BUCoeff Q e o A B h) G ∧
      BVOutside Q e o (fun p => BSzGrid Q e o A B h l t V W U p ∧
        ∀ k R, BORepeat Q e o U k R → BVuJump Q e o l k t (BUCoeff Q e o A B h) R p) ∧
      ∀ v b, ZRational Q e o v → BPoClear Q e o j v → rc_count Q e o b →
        BVOutside Q e o (fun p => (BInGrid Q e o A B h l r t V G p ∧
          BPtMarks Q e o A B h V v b p) ∧ BSzGrid Q e o A B h l t V W U p ∧
          ∀ k R, BORepeat Q e o U k R → BVuJump Q e o l k t (BUCoeff Q e o A B h) R p)

/-- Even with all of these comparisons together, the list test at
    any positive depth is equivalent to the first independent step. -/
theorem bvu_single (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BInStack Q e o (BUCoeff Q e o A B h) l U)
    (rows : BVuRows Q e o j l (BUCoeff Q e o A B h) U W)
    (walk : BORepeat Q e o (BUCoeff Q e o A B h) l H)
    (hi : rc_count Q e o i) (il : IntrinsicSum Q i e l) :
    BUIndependent Q e o A B e ↔ BVuTest Q e o A B h j i l H U W := by
  have old := bpt_single w two prime hA hB mask nh walk hi il
  constructor
  · intro first
    obtain ⟨F,V,s,t,r,G,list,cube,st,pow,sub,seen,jr,rr,stack,read,grid⟩ := old.mp first
    have all := bvu_list w two prime hA hB mask nh path rows cube st pow
    exact ⟨F,V,s,t,r,G,list,cube,st,pow,sub,seen,jr,rr,stack,read,all,
      fun v b rv clear hb => bv_join w (grid v b rv clear hb) all⟩
  rintro ⟨F,V,s,t,r,G,list,cube,st,pow,sub,seen,jr,rr,stack,read,_,grid⟩
  refine old.mpr ⟨F,V,s,t,r,G,list,cube,st,pow,sub,seen,jr,rr,stack,read,?_⟩
  intro v b rv clear hb
  exact bv_map (grid v b rv clear hb) (fun _ _ both => both.1)

#print axioms bvu_list
#print axioms BVuTest
#print axioms bvu_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
