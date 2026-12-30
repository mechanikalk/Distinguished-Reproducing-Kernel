import BSgSeparate
import BSgFresh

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

/-- Moving the representative of the inserted point preserves the
    scan at each prime and leaves its signed test unchanged. -/
theorem bsg_move (xa : SameRow Q x a) (yb : SameRow Q y b)
    (hit : BSgAt Q e o A B (BVInsert Q F x y) G p) :
    BSgAt Q e o A B (BVInsert Q F a b) G p := by
  obtain ⟨c,N,⟨m,r,s,pp,read,re⟩,ce,rule⟩ := hit
  refine ⟨c,N,⟨m,r,s,pp,bv_scan read ?_,re⟩,ce,rule⟩
  intro t
  constructor
  · rintro ⟨good,no⟩
    refine ⟨good,?_⟩
    rintro ⟨u,v,old|⟨ua,vb⟩,cell⟩
    · exact no ⟨u,v,.inl old,cell⟩
    exact no ⟨u,v,.inr ⟨am_trans ua (am_rev xa),am_trans vb (am_rev yb)⟩,cell⟩
  rintro ⟨good,no⟩
  refine ⟨good,?_⟩
  rintro ⟨u,v,old|⟨ux,vy⟩,cell⟩
  · exact no ⟨u,v,.inl old,cell⟩
  exact no ⟨u,v,.inr ⟨am_trans ux xa,am_trans vy yb⟩,cell⟩

theorem bsg_all (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) j G)
    (ij : IntrinsicSum Q i e j) (left : BCuList Q e o A B k H)
    (right : BCuList Q e o A B i F) (away : ∀ a b, H a b → BCuFresh Q F a b) :
    BVOutside Q e o (fun p => ∀ a b, H a b → BSgAt Q e o A B (BVInsert Q F a b) G p) := by
  refine left (fun _ J => (∀ a b, J a b → BCuFresh Q F a b) →
    BVOutside Q e o (fun p => ∀ a b, J a b → BSgAt Q e o A B (BVInsert Q F a b) G p))
    ?_ ?_ away
  · exact fun _ _ _ => bv_all w (fun _ _ _ _ bad => bad.elim)
  intro _ _ J x y ih _ pt _ clean
  have last := bcu_insert right ij pt (clean x y (.inr ⟨am_refl,am_refl⟩))
  have fit := (bsg_fit w hA hB mask nh last path).mpr am_refl
  refine bv_map (bv_join w (ih (fun a b hit => clean a b (.inl hit))) fit) ?_
  rintro _ _ ⟨early,now⟩ a b (hit|⟨ax,by'⟩)
  · exact early a b hit
  exact bsg_move (am_rev ax) (am_rev by') now

/-- The unmodified tallies agree at every layer. A single further
    insertion, chosen from H after the prime, separates the two tests. -/
def BSgCompare (Q : X → X → Prop) (e o A B : X) (H F G : X → X → Prop) (p : X) : Prop :=
  (∀ t, BVMarked Q e o p H t → ¬ BVMarked Q e o p F t) ∧
  (∀ N, BVTally Q e o A B p H N ↔ BVTally Q e o A B p F N) ∧
  (∀ U, BSgAt Q e o A B H U p ↔ BSgAt Q e o A B F U p) ∧
  ¬ BSgAt Q e o A B H G p ∧
  ∀ a b, H a b → (¬ BSgAt Q e o A B (BVInsert Q H a b) G p) ∧
    BSgAt Q e o A B (BVInsert Q F a b) G p

theorem bsg_compare (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) j G)
    (ij : IntrinsicSum Q i e j) (left : BCuList Q e o A B i H)
    (right : BCuList Q e o A B i F) (away : ∀ a b, H a b → BCuFresh Q F a b) :
    BVOutside Q e o (BSgCompare Q e o A B H F G) := by
  have same := bsg_equal w hA hB left right
  have gap := bsg_gap w hA hB mask nh left path ij
  have all := bsg_all w hA hB mask nh path ij left right away
  refine bv_map (bv_join w (bv_join w (bsg_separate w left right away) same)
    (bv_join w gap all)) ?_
  rintro p hp ⟨⟨apart,eq,agree⟩,test,add⟩
  have no : ¬ BSgAt Q e o A B H G p := fun hit => bp_odd_one w hp (test.mp hit)
  refine ⟨apart,eq,agree,no,?_⟩
  intro a b hit
  refine ⟨?_,add a b hit⟩
  rintro ⟨c,N,tally,ce,check⟩
  exact no ⟨c,N,(bsg_same_tally w left hit).mp tally,ce,check⟩

#print axioms bsg_move
#print axioms bsg_all
#print axioms BSgCompare
#print axioms bsg_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
