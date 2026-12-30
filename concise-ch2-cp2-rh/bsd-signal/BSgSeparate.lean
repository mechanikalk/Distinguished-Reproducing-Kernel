import BSgMany
import BSgFit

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

/-- Disjoint signed sets of marks remain disjoint as sets of cells
    after a single finite omission. -/
theorem bsg_separate (w : rw_marked Q e o f M D P)
    (left : BCuList Q e o A B i H) (right : BCuList Q e o A B k F)
    (away : ∀ a b, H a b → BCuFresh Q F a b) :
    BVOutside Q e o (fun p => ∀ t, BVMarked Q e o p H t → ¬ BVMarked Q e o p F t) := by
  refine left (fun _ J => (∀ a b, J a b → BCuFresh Q F a b) →
    BVOutside Q e o (fun p => ∀ t, BVMarked Q e o p J t → ¬ BVMarked Q e o p F t))
    ?_ ?_ away
  · intro _ _ _
    refine bv_all w ?_
    rintro _ _ _ ⟨_,_,bad,_⟩
    exact bad.elim
  intro _ _ J a b ih _ pt _ all
  have old := ih (fun x y h => all x y (.inl h))
  have last := bcu_avoid w right pt (all a b (.inr ⟨am_refl,am_refl⟩))
  refine bv_map (bv_join w old last) ?_
  rintro _ _ ⟨earlier,now⟩ t ⟨x,y,hit|⟨xa,yb⟩,cell⟩
  · exact earlier t ⟨x,y,hit,cell⟩
  exact now t (bv_cell_move w cell xa yb am_refl)

/-- With the same number of marks, the tallies themselves agree as
    relations. This holds before any layer or clearing is chosen. -/
theorem bsg_equal (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (left : BCuList Q e o A B i H) (right : BCuList Q e o A B i F) :
    BVOutside Q e o (fun p => (∀ N, BVTally Q e o A B p H N ↔ BVTally Q e o A B p F N) ∧
      ∀ G, BSgAt Q e o A B H G p ↔ BSgAt Q e o A B F G p) := by
  refine bv_map (bv_join w (bcu_loss w hA hB left) (bcu_loss w hA hB right)) ?_
  rintro p hp ⟨one,two⟩
  obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
  obtain ⟨u,hu,ui⟩ := one N grid
  obtain ⟨v,hv,vi⟩ := two N grid
  have uv := (an_group w).cancel (an_swap w ui) (an_swap w vi) am_refl
  have move : ∀ (J : X → X → Prop) a b, BVTally Q e o A B p J a → SameRow Q a b →
      BVTally Q e o A B p J b := by
    rintro _ _ _ ⟨m,c,r,pp,read,ce⟩ ab
    exact ⟨m,c,r,pp,read,(ag_rows w am_refl am_refl ab).mp ce⟩
  have both : ∀ r, BVTally Q e o A B p H r ↔ BVTally Q e o A B p F r :=
    fun r => ⟨fun hit => move F v r hv (am_trans (am_rev uv) (bv_single w hu hit)),
      fun hit => move H u r hu (am_trans uv (bv_single w hv hit))⟩
  refine ⟨both,?_⟩
  intro G
  constructor
  · rintro ⟨c,r,hit,test⟩
    exact ⟨c,r,(both r).mp hit,test⟩
  rintro ⟨c,r,hit,test⟩
  exact ⟨c,r,(both r).mpr hit,test⟩

#print axioms bsg_separate
#print axioms bsg_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
