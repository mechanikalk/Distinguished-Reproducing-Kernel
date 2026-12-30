import BSxKeep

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

/-- Test x against all visible marks from C and u against all
    visible marks from C[x]. Also observe x after actually marking u.
    The old list and the next row are the same in both orders. -/
def BSxPair (Q : X → X → Prop) (e o A B h j : X) (C : X → Prop)
    (F G H : X → X → Prop) (u y x a : X) : Prop :=
  BUSpan Q e o A B C u x ∧ BSxKeep Q e o A B h j C F G H x a ∧
    BSxKeep Q e o A B h j (BUSpan Q e o A B C x) F G H u y ∧
    BPtSeen Q e o A B h j (BVInsert Q F u y) H x a

theorem bsx_pair (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (il : IntrinsicSum Q i e l)
    (next : BORepeat Q e o (BUCoeff Q e o A B h) l H)
    (list : BVList Q e o A B i F) (old : BUClosed Q e o A B C)
    (seen : BPtSeen Q e o A B h j F G u y) :
    BSxPair Q e o A B h j C F G H u y x a ↔
      BUSpan Q e o A B C u x ∧ ¬ C x ∧ ¬ BUSpan Q e o A B C x u ∧
      BPtSeen Q e o A B h j (BVInsert Q F u y) H x a := by
  have first := bsx_keep (x:=x) (y:=a) w two prime hA hB mask nh path il next list old
  obtain ⟨point,_,fresh⟩ := (bpt_same w two prime hA hB mask nh path list).mp seen
  have span := bu_span w old ⟨y,point⟩
  constructor
  · rintro ⟨ux,left,right,after⟩
    have closed := bu_span w old (span.1 x ux)
    exact ⟨ux,(first.mp left).2,
      ((bsx_keep w two prime hA hB mask nh path il next list closed).mp right).2,after⟩
  rintro ⟨ux,cx,xu,after⟩
  have closed := bu_span w old (span.1 x ux)
  obtain ⟨pt,pole,new⟩ :=
    (bpt_same w two prime hA hB mask nh next (bv_insert list il point fresh)).mp after
  have before := (bpt_same w two prime hA hB mask nh path list).mpr
    ⟨pt,pole,fun b v hit => new b v (.inl hit)⟩
  exact ⟨ux,first.mpr ⟨before,cx⟩,
    (bsx_keep w two prime hA hB mask nh path il next list closed).mpr ⟨seen,xu⟩,after⟩

#print axioms BSxPair
#print axioms bsx_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
