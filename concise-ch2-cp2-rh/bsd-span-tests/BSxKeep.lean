import BPtReturn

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

/-- Keep this very pair after any one of the visible pairs in C
    is marked. The earlier marks and both rows are fixed. -/
def BSxKeep (Q : X → X → Prop) (e o A B h j : X) (C : X → Prop)
    (F G H : X → X → Prop) (x y : X) : Prop :=
  BPtSeen Q e o A B h j F G x y ∧
    ∀ a b, C a → BPtSeen Q e o A B h j F G a b →
      BPtSeen Q e o A B h j (BVInsert Q F a b) H x y

/-- Inserting the pair forbids even one more observation of either
    sign of this pair. No asymptotic estimate is used. -/
theorem bsx_self (w : rw_marked Q e o f M D P)
    (yz : IntrinsicSum Q y z o) :
    ¬ BPtMark Q e o A B h (BVInsert Q F x y) H x y z c p a n d q := by
  rintro ⟨⟨_,r,_,_,_,_,cr,_,_,_,_,left,right⟩,t,nt,pick⟩
  rcases pick with ⟨cell,_⟩|⟨cell,_⟩
  · exact (bpt_both w left right cr (an_swap w yz) nt cell).2
      x y (.inr ⟨am_refl,am_refl⟩) am_refl am_refl
  exact (bpt_both w left right cr yz nt cell).1
    x y (.inr ⟨am_refl,am_refl⟩) am_refl am_refl

/-- Exclusion needs no closure, list, coefficient or path premise.
    One surviving observation after self-insertion would suffice. -/
theorem bsx_exclude (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o j)
    (test : BSxKeep Q e o A B h j C F G H x y) : ¬ C x := by
  intro cx
  obtain ⟨_,_,z,_,yz,_,_,all⟩ := test.2 x y cx test.1
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,mark,_⟩ :=
    bv_witness w (all o (zr_whole w ho) (bpo_whole w prime ho) o (rc_null am_refl))
  exact bsx_self w yz mark

/-- The competing point may be the candidate itself. Testing only
    a chosen competitor would lose the forward implication. -/
theorem bsx_keep (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (il : IntrinsicSum Q i e l)
    (next : BORepeat Q e o (BUCoeff Q e o A B h) l H)
    (list : BVList Q e o A B i F) (old : BUClosed Q e o A B C) :
    BSxKeep Q e o A B h j C F G H x y ↔ BPtSeen Q e o A B h j F G x y ∧ ¬ C x := by
  constructor
  · exact fun keep => ⟨keep.1,bsx_exclude w prime keep⟩
  rintro ⟨seen,miss⟩
  obtain ⟨pt,pole,new⟩ := (bpt_same w two prime hA hB mask nh path list).mp seen
  refine ⟨seen,?_⟩
  intro a b ca other
  obtain ⟨point,_,fresh⟩ := (bpt_same w two prime hA hB mask nh path list).mp other
  refine (bpt_same w two prime hA hB mask nh next (bv_insert list il point fresh)).mpr
    ⟨pt,pole,?_⟩
  rintro u v (earlier|⟨ua,_⟩) xu
  · exact new u v earlier xu
  exact miss (old.2.1 a x ca (am_rev (am_trans xu ua)))

#print axioms BSxKeep
#print axioms bsx_self
#print axioms bsx_exclude
#print axioms bsx_keep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
