import BNgReturn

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

/-- Use the two deletions on the same column. Measure d by the
    distance between the actual removed indices, in rows of length p. -/
def BPtGap (Q : X → X → Prop) (e o A B h : X) (F G : X → X → Prop)
    (c p a n d : X) : Prop :=
  rc_count Q e o d ∧ ∃ r m t u l, IntrinsicSum Q c r p ∧
    IntrinsicSum Q n e t ∧ IntrinsicSum Q m e u ∧
    am_mul Q e o p d l ∧ IntrinsicSum Q t l u ∧
    BOrLoss Q e o A B h F G c p a n ∧ BOrLoss Q e o A B h F G r p a m

theorem bpt_pair (w : rw_marked Q e o f M D P)
    (cr : IntrinsicSum Q c r p) (lt : Smaller Q e o c r)
    (left : BOrLoss Q e o A B h F G c p a n)
    (right : BOrLoss Q e o A B h F G r p a m) :
    ∃ d, BPtGap Q e o A B h F G c p a n d := by
  obtain ⟨d,hd,_,cd⟩ := lt
  obtain ⟨_,_,_,⟨_,_,_,v,pc,va⟩,_,t,_,_,_,_,_,_,_,nt,_⟩ := id left
  obtain ⟨_,_,_,⟨_,_,_,x,pr,xa⟩,_,u,_,_,_,_,_,_,_,mu,_⟩ := id right
  obtain ⟨l,_,pd⟩ := cd_mul w left.1.1 hd
  exact ⟨d,hd,r,m,t,u,l,cr,nt,mu,pd,
    bp_swap w (bp_swap w (ag_distrib w cd pc pd pr) xa va) mu nt,left,right⟩

/-- The positions have no adjustable separation. -/
theorem bpt_exact (w : rw_marked Q e o f M D P)
    (gap : BPtGap Q e o A B h F G c p a n d)
    (cc : IntrinsicSum Q c c b) : IntrinsicSum Q b d p := by
  obtain ⟨hd,r,m,t,u,l,cr,nt,mu,pd,tl,left,right⟩ := gap
  obtain ⟨_,_,_,v,pc,va⟩ := left.2.2.2.1
  obtain ⟨_,_,_,x,pr,xa⟩ := right.2.2.2.1
  have grp := an_group w
  obtain ⟨z,cd⟩ := grp.reversible.toProbeSum.total c d
  obtain ⟨y,_,pz⟩ := cd_mul w left.1.1 (count_add w left.2.2.2.1.1 hd cd)
  obtain ⟨j,nl⟩ := grp.reversible.toProbeSum.total n l
  obtain ⟨k,vl⟩ := grp.reversible.toProbeSum.total v l
  have jm := grp.cancel (an_swap w (bp_swap w nt tl nl)) (an_swap w mu) am_refl
  have kx := grp.cancel (an_swap w (bp_swap w va nl vl)) (an_swap w xa) jm
  have yx := am_trans (grp.single (ag_distrib w cd pc pd pz) vl) kx
  have zr := (am_cancel w left.1.2.1 pz pr).mpr yx
  exact defect_assoc w cc ((ag_rows w am_refl am_refl zr).mp cd) cr

#print axioms BPtGap
#print axioms bpt_pair
#print axioms bpt_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
