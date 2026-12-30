import BPtGap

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

/-- Read the position difference with the sign pointing from z to y.
    The lower cell can carry either sign. -/
def BPtMark (Q : X → X → Prop) (e o A B h : X) (F G : X → X → Prop)
    (x y z c p a n d q : X) : Prop :=
  BPtGap Q e o A B h F G c p a n d ∧ ∃ t, IntrinsicSum Q n e t ∧
    ((BVCell Q e o p x z t ∧ SameRow Q d q) ∨
     (BVCell Q e o p x y t ∧ IntrinsicSum Q d q o))

/-- A fixed rational candidate must survive every comparison with
    a rational difference clearable by an odd multiplier. The width
    factor k stays fixed before the comparison and the lower cutoff. -/
def BPtSeen (Q : X → X → Prop) (e o A B h j : X) (F G : X → X → Prop) (x y : X) : Prop :=
  ZRational Q e o x ∧ ZRational Q e o y ∧ ∃ z k, IntrinsicSum Q y z o ∧
    rc_count Q e o k ∧ ¬ SameRow Q k o ∧
    ∀ v, ZRational Q e o v → BPoClear Q e o j v →
    ∀ b, rc_count Q e o b → BVOutside Q e o (fun p =>
      ∃ c a n d q l, Within Q e o b c ∧ BPtMark Q e o A B h F G x y z c p a n d q ∧
        am_mul Q e o k d l ∧ Within Q e o p l ∧ ¬ BVAt Q e o p v q)

/-- A second presentation of the upper ordinate has the same
    difference from the lower one. -/
theorem bpt_align (w : rw_marked Q e o f M D P)
    (gap : BPtGap Q e o A B h F G c p a n d)
    (cr : IntrinsicSum Q c r p) : IntrinsicSum Q c d r := by
  have grp := an_group w
  obtain ⟨k,cc⟩ := grp.reversible.toProbeSum.total c c
  obtain ⟨s,cd⟩ := grp.reversible.toProbeSum.total c d
  have cs := az_rotate w cc cd (bpt_exact w gap cc)
  exact (ag_rows w am_refl am_refl (grp.cancel cs cr am_refl)).mp cd

theorem bpt_residue (w : rw_marked Q e o f M D P)
    (yz : IntrinsicSum Q y z o) (zv : IntrinsicSum Q z v y)
    (mark : BPtMark Q e o A B h F G x y z c p a n d q) :
    BVAt Q e o p v q := by
  obtain ⟨gap,t,nt,pick⟩ := mark
  obtain ⟨hd,r,_,_,_,_,cr,_,_,_,_,left,_⟩ := id gap
  have hp := left.1
  have div := left.2.2.2.1
  have grp := an_group w
  have dr := bpt_align w gap cr
  have np : BVNull Q e o p p := ⟨e,e,p,count_one w,
    fun hit => bp_odd_one w hp (bhc_signed hit),.inl (count_one w),
    am_one_left,am_one_right w (cd_axis w hp.1)⟩
  obtain ⟨g,pg⟩ := grp.reversible.onto p o
  have op : BVAt Q e o p o p :=
    ⟨g,pg,bv_null_diff w hp np (bv_blank w (bv_equal w hp am_refl)) pg⟩
  rcases pick with ⟨cell,dq⟩|⟨cell,dq⟩
  · have zc := bam_cell w hp cell nt div
    have yr := bv_diff w hp zc op (an_swap w yz) cr
    exact bv_at_move w (bv_diff w hp zc yr zv dr) am_refl dq
  have yc := bam_cell w hp cell nt div
  have zr := bv_diff w hp yc op yz cr
  exact bv_diff w hp zr yc zv (ro_back w dr dq)

#print axioms BPtMark
#print axioms BPtSeen
#print axioms bpt_align
#print axioms bpt_residue
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
