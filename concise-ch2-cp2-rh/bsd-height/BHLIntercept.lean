import BHForm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {A B C F G H K L R S T U V W Z : X}

/-- Keep the oriented change s from 4B to A alongside its count
    magnitude d. Both readings have the same square. -/
theorem bhl_gap (w : rw_marked Q e o f M D P)
    (nj : IntrinsicSum Q n n j) (xr : IntrinsicSum Q x n r)
    (nx : ¬ SameRow Q n x) (nB : ¬ SameRow Q B o)
    (Br : am_mul Q e o B r A) (jB : am_mul Q e o j B v)
    (gap : BHGap Q e o A v d) :
    ¬ SameRow Q d o ∧ ∃ s S, IntrinsicSum Q v s A ∧
      am_mul Q e o s s S ∧ am_mul Q e o d d S := by
  have grp := an_group w
  have av : ¬ SameRow Q A v := fun eq =>
    nx (grp.cancel nj (an_swap w xr)
      ((am_cancel w nB (aq_comm w jB (ad_axis w Br)) Br).mpr (am_rev eq)))
  obtain ⟨S,dd,_⟩ := am_total w (cd_axis w gap.1) d
  rcases gap.2 with ad|vd
  · obtain ⟨s,ds⟩ := grp.reversible.onto d o
    exact ⟨fun nz => av ((rc_add_zero w nz).mp ad),s,S,ro_back w ad ds,bs_neg_sq w dd ds,dd⟩
  exact ⟨fun nz => av (am_rev ((rc_add_zero w nz).mp vd)),d,S,vd,dd,dd⟩

/-- If the line has intercept p at the anchor and the anchor slope
    at x is m, the two readings give (A−4B)p = 4A(1−m). -/
theorem bhl_intercept (w : rw_marked Q e o f M D P)
    (nj : IntrinsicSum Q n n j) (xr : IntrinsicSum Q x n r)
    (Br : am_mul Q e o B r A) (jB : am_mul Q e o j B v)
    (rm : am_mul Q e o r m U) (jA : am_mul Q e o j A K)
    (first : BPLineAt Q e o n L p n j) (last : BPLineAt Q e o n L p x U)
    (vs : IntrinsicSum Q v s A) (my : IntrinsicSum Q m y e)
    (sp : am_mul Q e o s p H) : am_mul Q e o K y H := by
  obtain ⟨_,_,nj',Lj',ip⟩ := first
  obtain ⟨_,_,xr',Lr',lp⟩ := last
  have grp := an_group w
  have rA := am_closed w Br (ad_axis w rm)
  have rv := am_closed w jB (ad_axis w Br)
  have rK := am_closed w jA rA
  have Lj := am_move w Lj' am_refl (grp.single nj' nj) am_refl
  have Lr := am_move w Lr' am_refl (grp.single xr' xr) am_refl
  have vr := am_compose w jB Br jA
  obtain ⟨_,LK,_⟩ := am_total w (ad_axis w Lj) K
  have Ai := packet_commute w Lj (aq_comm w jA rA) LK
  have vl := packet_commute w Lr vr LK
  obtain ⟨_,vp,_⟩ := am_total w rv p
  obtain ⟨_,Ap,_⟩ := am_total w rA p
  obtain ⟨_,vU,_⟩ := am_total w rv U
  have Km := am_compose w vr rm vU
  have row := ag_distrib w ip Ai Ap (aq_comm w jA rA)
  have col := ag_distrib w lp vl vp vU
  have sum := defect_assoc w col (ad_right w grp vs vp sp Ap) row
  obtain ⟨_,Ky,_⟩ := am_total w rK y
  exact am_move w Ky am_refl am_refl
    (grp.cancel (ag_distrib w my Km Ky (am_one_right w rK)) sum am_refl)

#print axioms bhl_gap
#print axioms bhl_intercept
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
