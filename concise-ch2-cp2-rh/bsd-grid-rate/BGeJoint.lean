import BGeLayer
import BGeTerms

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

/-- Either part of the split can be read against the full total. -/
theorem bge_flip (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (path : BORepeat Q e o F i G)
    (ij : IntrinsicSum Q i e j) (ok : BFsTest Q e o C)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (rate : BGeRead Q e o (fun n => ¬ C n) G c b) (az : IntrinsicSum Q a c o) :
    BOFades Q e o F j ↔ BGeRead Q e o C G a b := by
  have data := (bo_layer w src path).2
  have left := bfs_keep w data ok
  have right := bfs_keep w data (bfs_neg ok)
  refine (bfs_thin w src (bo_more path ij)).trans
    (bge_rest w (bo_repeat_data w right) (bo_repeat_data w left) (bo_repeat_data w data)
      (whole_neg w (.inl ha) az) hb nb ?_ rate (an_swap w az))
  exact fun _ _ _ _ _ _ ny nx nz => an_swap w (bmo_loss_div w left right (bfs_add w data ok) nx ny nz)

/-- At the requested depth the trial predicts two opposite contributions.
    Realization tests the first. Given either contribution, fading tests the other. -/
theorem bge_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h) (wide : BCeWide Q e o r p)
    (trial : BCeTrial Q e o A B j C F) (inside : ∀ x y, F x y → BCeIn Q e o r x y)
    (terms : BGeTerms Q e o A B p i j F v u c) :
    (BVPick Q e o A B j C F ↔ BGeRead Q e o (BFsInside Q e o p) G v u) ∧
    (BVPick Q e o A B j C F →
      (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BGeRead Q e o (fun n => ¬ BFsInside Q e o p n) G c u)) ∧
    (BGeRead Q e o (fun n => ¬ BFsInside Q e o p n) G c u →
      (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BVPick Q e o A B j C F)) := by
  obtain ⟨a,s,x,d,l,y,read,aj,xe,hl,le,pv,ly,dy,vc⟩ := terms
  have src := (bu_reading w hA hB mask).1
  have test := bge_pick w hr ar br mask hp ph wide trial inside read aj xe path ij hl le pv ly dy
  obtain ⟨_,_,count⟩ := read
  have hx := count_add w (count_read_counts w count).2.1 (rc_succ (bo_layer w src path).1 ij) aj
  have nl := fun eq => hp.2.2.1 (am_rev ((rc_add_zero w eq).mp (an_swap w le)))
  have hv := bmo_count w hp.1 pv
  have hu := count_mul w (rc_succ hx xe) (bmo_count w hl ly) dy
  have nu := aq_live w dy (roc_live w hx xe) (bmo_live w nl ly)
  have ok := bfs_inside w hp.1
  exact ⟨test,fun pick => bge_layer w src path ij ok hv hu nu (test.mp pick) vc,
    fun rest => (bge_flip w src path ij ok hv hu nu rest vc).trans test.symm⟩

#print axioms bge_flip
#print axioms bge_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
