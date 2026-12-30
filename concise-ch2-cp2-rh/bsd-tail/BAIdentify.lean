import BARead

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Removing either fresh point gives the same count. Their index
    sums agree exactly when both rational coordinates agree. -/
theorem ba_two (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (list : BVList Q e o A B j F)
    (pt : BUPoint Q e o A B x y) (fresh : BVFresh Q F x)
    (other : BUPoint Q e o A B z v) (new : BVFresh Q F z) :
    BVOutside Q e o (fun p => ∃ a b u r,
      BARead Q e o A B p (BVInsert Q F x y) a u ∧
      BARead Q e o A B p (BVInsert Q F z v) b r ∧
      SameRow Q a b ∧ (SameRow Q u r ↔ SameRow Q x z ∧ SameRow Q y v)) := by
  have cuts := bv_join w (ba_remove w hA hB list pt fresh) (ba_remove w hA hB list other new)
  refine bv_map (bv_join w cuts (bv_join w (bv_loss w hA hB list) (ba_cells w pt other))) ?_
  rintro p hp ⟨⟨first,second⟩,loss,cells⟩
  obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
  obtain ⟨_,⟨m,c,s,pp,read,_⟩,_⟩ := loss N grid
  obtain ⟨a,u,i,l,atI,ae,ui⟩ := first c s ⟨m,pp,read⟩
  obtain ⟨b,r,k,h',atK,be,rk⟩ := second c s ⟨m,pp,read⟩
  have grp := an_group w
  refine ⟨a,b,u,r,l,h',rc_injective w ae be am_refl,?_⟩
  refine Iff.trans ?_ (cells i k atI atK)
  exact ⟨fun ur => grp.cancel ((ag_rows w ur am_refl am_refl).mp ui) rk am_refl,
    fun ik => grp.cancel (an_swap w ((ag_rows w am_refl ik am_refl).mp ui))
      (an_swap w rk) am_refl⟩

/-- This comparison observes only the second output of each scan. -/
def BASums (Q : X → X → Prop) (e o A B : X) (F G : X → X → Prop) : Prop :=
  BVOutside Q e o (fun p => ∃ a b u r, BARead Q e o A B p F a u ∧
    BARead Q e o A B p G b r ∧ SameRow Q u r)

theorem ba_identify (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (list : BVList Q e o A B j F)
    (pt : BUPoint Q e o A B x y) (fresh : BVFresh Q F x)
    (other : BUPoint Q e o A B z v) (new : BVFresh Q F z) :
    BASums Q e o A B (BVInsert Q F x y) (BVInsert Q F z v) ↔
      SameRow Q x z ∧ SameRow Q y v := by
  have two := ba_two w hA hB list pt fresh other new
  constructor
  · intro sums
    obtain ⟨_,_,_,_,⟨_,_,_,_,l,r,_,eq⟩,_,_,_,_,a,b,ab⟩ := bv_witness w (bv_join w two sums)
    exact eq.mp (am_trans (ba_single w l a).2 (am_trans ab (ba_single w b r).2))
  intro same
  refine bv_map two ?_
  rintro _ _ ⟨a,b,u,r,l,h',_,eq⟩
  exact ⟨a,b,u,r,l,h',eq.mpr same⟩

#print axioms ba_two
#print axioms BASums
#print axioms ba_identify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
