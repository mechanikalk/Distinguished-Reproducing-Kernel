import BVLoss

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- Compare the remaining cells with the reading at each prime.
    This asks neither for a length nor for an independent family. -/
def BVFit (Q : X → X → Prop) (e o A B : X) (F G : X → X → Prop) : Prop :=
  BVOutside Q e o (fun p => ∃ R, BVTally Q e o A B p F R ∧
    ∀ v T, G p v → IntrinsicSum Q e p T → IntrinsicSum Q R v T)

/-- The loss in one grid is the depth if and only if the remaining
    projective count and the reading add to one plus the index. -/
theorem bv_balance (w : rw_marked Q e o f M D P) (rs : IntrinsicSum Q R s N)
    (nv : IntrinsicSum Q N v S) (tj : IntrinsicSum Q T j S) :
    IntrinsicSum Q R v T ↔ SameRow Q s j := by
  have grp := an_group w
  constructor
  · intro rv
    exact grp.cancel (bp_swap w rs nv rv) tj am_refl
  intro sj
  obtain ⟨l,rv⟩ := grp.reversible.toProbeSum.total R v
  have ls := bp_swap w rs nv rv
  have lt := grp.cancel (an_swap w ((ag_rows w am_refl sj am_refl).mp ls)) (an_swap w tj) am_refl
  exact (ag_rows w am_refl am_refl lt).mp rv

/-- The count outside a common exception set detects the depth exactly.
    This conclusion holds even when the positions are dependent. -/
theorem bv_fit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (marks : BVList Q e o A B s F)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j G) :
    BVFit Q e o A B F G ↔ SameRow Q s j := by
  have law := bu_reading w hA hB mask
  have layer := law.2.2.2 j G path
  have test := bv_join w (bv_keep ((bu_mask w hA hB).2 h mask).1 nh) (bv_loss w hA hB marks)
  have plus := (an_group w).reversible.toProbeSum.total
  constructor
  · intro fit
    obtain ⟨p,_,hp,_,⟨ph,loss⟩,R,rest,rule⟩ := bv_witness w (bv_join w test fit)
    obtain ⟨N,grid,_⟩ := (law.2.1 p hp).1
    obtain ⟨U,also,us⟩ := loss N grid
    obtain ⟨T,ep⟩ := plus e p
    obtain ⟨S,tj⟩ := plus T j
    obtain ⟨v,got⟩ := layer.1.1 p hp.1 hp.2.1
    have nv := layer.2.2.1 p N T S v hp ph grid ep tj got
    exact (bv_balance w us nv tj).mp
      ((ag_rows w (bv_single w rest also) am_refl am_refl).mp (rule v T got ep))
  intro sj
  refine bv_map test ?_
  rintro p hp ⟨ph,loss⟩
  obtain ⟨N,grid,_⟩ := (law.2.1 p hp).1
  obtain ⟨R,rest,rs⟩ := loss N grid
  refine ⟨R,rest,?_⟩
  intro v T got ep
  obtain ⟨S,tj⟩ := plus T j
  exact (bv_balance w rs (layer.2.2.1 p N T S v hp ph grid ep tj got) tj).mpr sj

#print axioms BVFit
#print axioms bv_balance
#print axioms bv_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
