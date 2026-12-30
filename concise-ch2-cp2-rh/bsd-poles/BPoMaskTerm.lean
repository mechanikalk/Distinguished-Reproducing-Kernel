import BPoMultiple

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c d n p q r s t u v x y z A B C R S T U V W Y Z : X}

/-- When c + A is a multiple, so is A² − c² by comparing the
    products with A and c. This gives the same test on c³ + A³. -/
theorem bpo_mask_cube (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hr : rc_count Q e o r)
    (clear : BPoClear Q e o n c) (ca : BPoClear Q e o n A)
    (cA : IntrinsicSum Q c A t) (mt : BPoMultiple Q e o n r t)
    (cube : hs_cube Q e o c Z) (other : hs_cube Q e o A C)
    (ZC : IntrinsicSum Q Z C s) : BPoMultiple Q e o n r s := by
  have grp := an_group w
  obtain ⟨U,cc,cU⟩ := cube
  obtain ⟨W,AA,AW⟩ := other
  have rc := ad_axis w cc
  have rA := ad_axis w AA
  have rt := an_sum_axis w rc rA cA
  obtain ⟨_,Ac,_⟩ := am_total w rA c
  obtain ⟨_,tc,_⟩ := am_total w rt c
  obtain ⟨_,tA,_⟩ := am_total w rt A
  have LU := an_swap w (ad_right w grp cA cc Ac tc)
  have LW := ad_right w grp cA (aq_comm w Ac rc) AA tA
  obtain ⟨d,Ud⟩ := grp.reversible.onto U W
  have md := bpo_multiple_sub w prime hr (bpo_multiple_mul w prime mt ca tA)
    (bpo_multiple_mul w prime mt clear tc) (an_swap w (bp_sum w LU LW Ud))
  have rd := az_diff_axis w (am_closed w cc rc) (am_closed w AA rA) Ud
  obtain ⟨_,AU,_⟩ := am_total w rA U
  obtain ⟨_,tU,_⟩ := am_total w rt U
  obtain ⟨_,dA,_⟩ := am_total w rd A
  have sum := defect_assoc w (ad_right w grp cA cU AU tU)
    (ag_distrib w Ud AU (aq_comm w dA rA) AW) ZC
  exact bpo_multiple_add w prime hr
    (bpo_multiple_mul w prime mt (bpo_mul w prime clear clear cc) tU)
    (bpo_multiple_mul w prime md ca dA) sum

/-- Write R=x³, p=2R and p+d=B. The point equation becomes
    y² = tx + d. Thus 2d is a multiple when both t and 2y are. -/
theorem bpo_mask_shift (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hr : rc_count Q e o r)
    (cx : BPoClear Q e o n x) (cy : BPoClear Q e o n y)
    (cA : IntrinsicSum Q c A t) (mt : BPoMultiple Q e o n r t)
    (ny : am_mul Q e o n y u) (mu : BPoMultiple Q e o n r u)
    (en : IntrinsicSum Q e n q) (qa : am_mul Q e o q a c)
    (ar : am_mul Q e o a x R) (nr : am_mul Q e o n R p)
    (Ax : am_mul Q e o A x S) (RS : IntrinsicSum Q R S T)
    (TB : IntrinsicSum Q T B Y) (yy : am_mul Q e o y y Y)
    (pd : IntrinsicSum Q p d B) (nd : am_mul Q e o n d v)
    (rx : Aligned Q e x) : BPoMultiple Q e o n r v := by
  have grp := an_group w
  have rn := cd_axis w prime.1
  have rt := an_sum_axis w (am_closed w qa (ad_axis w ar)) (ad_axis w Ax) cA
  obtain ⟨_,qr,_⟩ := am_total w (ad_axis w qa) R
  obtain ⟨L,tx,_⟩ := am_total w rt x
  have Tp := bp_swap w (ad_right w grp en am_one_left nr qr)
    (ad_right w grp cA (am_compose w qa ar qr) Ax tx) RS
  have Ld := defect_assoc w Tp pd TB
  obtain ⟨_,nL,_⟩ := am_total w rn L
  obtain ⟨_,nY,_⟩ := am_total w rn Y
  have mY := bpo_multiple_mul w prime mu cy (am_compose w ny yy nY)
  have mL := bpo_multiple_mul w prime (bpo_multiple_mul w prime mt cx tx)
    (bpo_whole w prime (.inl prime.1)) (aq_comm w nL (am_closed w tx rx))
  exact bpo_multiple_sub w prime hr mY mL (an_swap w (ag_distrib w Ld nL nd nY))

/-- Lift the doubled gap to the difference of squares, retaining its
    exact multiplier. No division by the doubled unit is needed. -/
theorem bpo_mask_square (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (cp : BPoClear Q e o n p) (cb : BPoClear Q e o n B)
    (pd : IntrinsicSum Q p d B) (nd : am_mul Q e o n d v)
    (mv : BPoMultiple Q e o n r v) (pp : am_mul Q e o p p U)
    (BB : am_mul Q e o B B V) :
    ∃ s z, IntrinsicSum Q U s V ∧ am_mul Q e o n s z ∧ BPoMultiple Q e o n r z := by
  obtain ⟨l,pB⟩ := (an_group w).reversible.toProbeSum.total p B
  obtain ⟨s,dl,_⟩ := am_total w (az_diff_axis w (ad_axis w pp) (ad_axis w BB) pd) l
  obtain ⟨z,ns,_⟩ := am_total w (cd_axis w prime.1) s
  exact ⟨s,z,bp_square_gap w pp BB pB pd dl,ns,
    bpo_multiple_mul w prime mv (bpo_add w prime cp cb pB) (am_compose w nd dl ns)⟩

#print axioms bpo_mask_cube
#print axioms bpo_mask_shift
#print axioms bpo_mask_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
