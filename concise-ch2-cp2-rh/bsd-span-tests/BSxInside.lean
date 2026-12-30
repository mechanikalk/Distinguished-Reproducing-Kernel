import BSxGrowth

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

/-- Use the history itself. For every nonempty selection, a visible
    point is already in C. It is free over the preceding family I,
    with its whole descent contained in C. The list F is unchanged. -/
theorem bsx_inside (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (pick : BVPick Q e o A B i C F) (ni : ¬ SameRow Q i o) :
    ∃ I u y, BUClosed Q e o A B I ∧
      (∃ r₁ S₁ x a, IntrinsicSum Q r₁ e i ∧ BVPick Q e o A B r₁ I S₁ ∧
        BUPoint Q e o A B x a ∧ BUFree Q e o A B I x ∧ ¬ BUSpan Q e o A B I u x ∧
        (∀ z, C z ↔ BUSpan Q e o A B I x z) ∧ (∀ z b, F z b ↔ BVInsert Q S₁ x a z b)) ∧
      (∀ v, I v → C v) ∧ C u ∧
      BPtSeen Q e o A B h j F G u y ∧ BUFree Q e o A B I u := by
  refine (pick (fun r R S => BVPick Q e o A B r R S ∧
    (BORepeat Q e o (BUCoeff Q e o A B h) r G → ¬ SameRow Q r o →
      ∃ I u y, BUClosed Q e o A B I ∧
        (∃ r₁ S₁ x a, IntrinsicSum Q r₁ e r ∧ BVPick Q e o A B r₁ I S₁ ∧
          BUPoint Q e o A B x a ∧ BUFree Q e o A B I x ∧ ¬ BUSpan Q e o A B I u x ∧
          (∀ z, R z ↔ BUSpan Q e o A B I x z) ∧ (∀ z b, S z b ↔ BVInsert Q S₁ x a z b)) ∧
        (∀ v, I v → R v) ∧ R u ∧
        BPtSeen Q e o A B h j S G u y ∧ BUFree Q e o A B I u)) ?_ ?_).2 path ni
  · exact fun _ ro => ⟨fun _ start _ => start _ ro,fun _ no => (no ro).elim⟩
  rintro r s I S x a ⟨prev,_⟩ rs pt free
  have picked : BVPick Q e o A B s (BUSpan Q e o A B I x) (BVInsert Q S x a) :=
    fun R start more => more r s I S x a (prev R start more) rs pt free
  refine ⟨picked,?_⟩
  intro layer _
  have old := (bu_closed w (bv_forget w prev).1).2
  have list := (bv_forget w picked).2.1
  obtain ⟨b,hb,all⟩ := bsx_room w two prime hA hB mask nh layer list old ⟨a,pt⟩ free
  obtain ⟨u,y,_,xu,iu,ux,_,seen,_⟩ := all b b hb hb
  exact ⟨I,u,y,old,⟨r,S,x,a,rs,prev,pt,free,ux,fun _ => ⟨fun v => v,fun v => v⟩,
    fun _ _ => ⟨fun v => v,fun v => v⟩⟩,fun _ => bu_old,xu,seen,bu_replace free xu iu⟩

/-- The same point and the same two rows. Testing all of C
    excludes it. Testing just the preceding family allows a full
    growth test, even using only points already generated in C. -/
theorem bsx_overlap (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (il : IntrinsicSum Q i e l)
    (next : BORepeat Q e o (BUCoeff Q e o A B h) l H)
    (pick : BVPick Q e o A B i C F) (ni : ¬ SameRow Q i o) :
    ∃ I u y, BUClosed Q e o A B I ∧
      (∃ r₁ S₁ x a, IntrinsicSum Q r₁ e i ∧ BVPick Q e o A B r₁ I S₁ ∧
        BUPoint Q e o A B x a ∧ BUFree Q e o A B I x ∧ ¬ BUSpan Q e o A B I u x ∧
        (∀ z, C z ↔ BUSpan Q e o A B I x z) ∧ (∀ z b, F z b ↔ BVInsert Q S₁ x a z b)) ∧
      C u ∧ BPtSeen Q e o A B h j F G u y ∧
      (∀ x, BUSpan Q e o A B I u x → C x) ∧
      BSxKeep Q e o A B h j I F G H u y ∧ ¬ BSxKeep Q e o A B h j C F G H u y ∧
      BSxStep Q e o A B h j I F G H u y ∧ ¬ BSxStep Q e o A B h j C F G H u y ∧
      ¬ BUFree Q e o A B C u ∧ ¬ BSxSmall Q e o A B h j C F G H u y ∧
      BPtRoom Q e o A B h j I (BVInsert Q F u y) H u ∧
      (BOFades Q e o (BUCoeff Q e o A B h) l ↔ BSxSmall Q e o A B h j I F G H u y) := by
  obtain ⟨I,u,y,old,prev,sub,cu,seen,free⟩ := bsx_inside w two prime hA hB mask nh path pick ni
  obtain ⟨chain,list,_⟩ := bv_forget w pick
  have closed := (bu_closed w chain).2
  have reject : ¬ BSxKeep Q e o A B h j C F G H u y :=
    fun test => ((bsx_keep w two prime hA hB mask nh path il next list closed).mp test).2 cu
  obtain ⟨pt,_,new⟩ := (bpt_same w two prime hA hB mask nh path list).mp seen
  exact ⟨I,u,y,old,prev,cu,seen,fun _ ux => ux C closed sub cu,
    (bsx_keep w two prime hA hB mask nh path il next list old).mpr ⟨seen,free.1⟩,
    reject,(bsx_step w two prime hA hB mask nh path il next list old).mpr ⟨seen,free⟩,
    fun step => reject step.1,fun f' => f'.1 cu,fun test => reject (bsx_force w prime hA hB mask nh next test).1,
    bsx_room w two prime hA hB mask nh next (bv_insert list il pt new) old ⟨y,pt⟩ free,
    bsx_growth w two prime hA hB mask nh path il next list old seen free⟩

#print axioms bsx_inside
#print axioms bsx_overlap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
