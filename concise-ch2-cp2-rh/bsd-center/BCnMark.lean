import BCnDecide
import BCnSmall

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

/-- A prime endpoint of the same average detects the branch of the
    prime cube. The clearing count has exactly one factor of p. -/
def BCnMark (Q : X → X → Prop) (e o A B h i : X) (H G : X → X → Prop) (p : X) : Prop :=
  ¬ CountDvd Q e o p h ∧
  ∃ u c r x b y, am_mul Q e o p p u ∧ CountRead Q e o (BVLeft Q e o A B p H) u c r ∧
    G p x ∧ IntrinsicSum Q c x p ∧ BSlFork Q e o (BUCoeff Q e o A B h) G i p b y ∧
    (∃ m l a, rc_count Q e o m ∧ ¬ CountDvd Q e o p m ∧ am_mul Q e o p m l ∧
      rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BACovers Q e o p l ∧
      BOTotal Q e o (BSpSlice Q e o G l) p a) ∧
    ∀ m l a, rc_count Q e o m → ¬ CountDvd Q e o p m → am_mul Q e o p m l →
      BOTotal Q e o (BSpSlice Q e o G l) p a →
      (BPEven Q e o p a ↔ SameRow Q c p) ∧
      ((¬ BPEven Q e o p a ∧ SameRow Q b p ∧ SameRow Q y x) ∨
        (BPEven Q e o p a ∧ SameRow Q b u ∧ Smaller Q e o y o))

theorem bcn_marks (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ni : ¬ SameRow Q i o) (more : BUAdvance Q e o A B j)
    (list : BVList Q e o A B i H) : BVOutside Q e o (BCnMark Q e o A B h i H G) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have marks := bsl_marks w hA hB mask nh path list
  have small := bcn_small w hA hB mask nh more path ni
  refine bv_map (bv_join w marks small) ?_
  rintro p hp ⟨⟨keep,u,c,r,x,b,y,pp,read,px,cx,fork,branch⟩,test⟩
  refine ⟨keep,u,c,r,x,b,y,pp,read,px,cx,fork,?_,?_⟩
  · obtain ⟨m,l,hm,miss,pm,hl,nl,cover⟩ := bcn_residue_cover w hp
    obtain ⟨a,mean⟩ := bcn_average_read w data hp.1 cover
    exact ⟨m,l,a,hm,miss,pm,hl,nl,cover,mean⟩
  intro m l a hm miss pm mean
  have iff' := bcn_decide w data hp hm miss pm px cx (test x px) mean
  refine ⟨iff',?_⟩
  rcases branch with ⟨no,rest⟩|⟨cp,rest⟩
  · exact .inl ⟨fun yes => no (iff'.mp yes),rest⟩
  exact .inr ⟨iff'.mpr cp,rest⟩

/-- At positive independent depth the actual pick supplies the marks.
    No condition on the size of the totals has been used. -/
theorem bcn_pick (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ni : ¬ SameRow Q i o) (free : BUIndependent Q e o A B i) :
    ∃ C H, BVPick Q e o A B i C H ∧ BVOutside Q e o (BCnMark Q e o A B h i H G) := by
  obtain ⟨j,hj,ji⟩ := (rc_cases (bo_layer w (bu_reading w hA hB mask).1 path).1).resolve_left ni
  have more := (bu_advance w hj ji).mp free
  obtain ⟨C,chain⟩ := free
  obtain ⟨H,pick⟩ := bv_pick chain
  exact ⟨C,H,pick,bcn_marks w hA hB mask nh path ni more (bv_forget w pick).2.1⟩

#print axioms BCnMark
#print axioms bcn_marks
#print axioms bcn_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
