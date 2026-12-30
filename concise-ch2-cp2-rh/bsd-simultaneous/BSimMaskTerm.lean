import BAmReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y A B C K R S T U V W Y Z : X}

/-- Write R=x³, p=nR and p+d=B. The point equation becomes
    y² = tx + d. Thus nd is a multiple when both t and ny are. -/
theorem bsim_mask_shift (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o m) (hn : rc_count Q e o n) (hr : rc_count Q e o r)
    (cx : BPoClear Q e o m x) (cy : BPoClear Q e o m y)
    (cA : IntrinsicSum Q c A t) (mt : BPoMultiple Q e o m r t)
    (ny : am_mul Q e o n y u) (mu : BPoMultiple Q e o m r u)
    (en : IntrinsicSum Q e n q) (qa : am_mul Q e o q a c)
    (ar : am_mul Q e o a x R) (nr : am_mul Q e o n R p)
    (Ax : am_mul Q e o A x S) (RS : IntrinsicSum Q R S T)
    (TB : IntrinsicSum Q T B Y) (yy : am_mul Q e o y y Y)
    (pd : IntrinsicSum Q p d B) (nd : am_mul Q e o n d v)
    (rx : Aligned Q e x) : BPoMultiple Q e o m r v := by
  have grp := an_group w
  have rn := cd_axis w hn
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
    (bpo_whole w prime (.inl hn)) (aq_comm w nL (am_closed w tx rx))
  exact bpo_multiple_sub w prime hr mY mL (an_swap w (ag_distrib w Ld nL nd nY))

/-- In the two mask terms the same product jZ = KU occurs.
    Combine the multiple Z+C and the scaled square gap n(V−U)
    to obtain the scaled mask sum. -/
theorem bsim_mask_balance (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o m) (hn : rc_count Q e o n) (hr : rc_count Q e o r)
    (hj : rc_count Q e o j) (hK : Whole Q e o K)
    (rs : Aligned Q e s) (rd : Aligned Q e d)
    (ZC : IntrinsicSum Q Z C s) (ms : BPoMultiple Q e o m r s)
    (Ud : IntrinsicSum Q U d V) (nd : am_mul Q e o n d v) (mv : BPoMultiple Q e o m r v)
    (jZ : am_mul Q e o j Z i) (KU : am_mul Q e o K U i)
    (jC : am_mul Q e o j C g) (KV : am_mul Q e o K V Y)
    (gY : IntrinsicSum Q g Y W) (nW : am_mul Q e o n W l) : BPoMultiple Q e o m r l := by
  have rn := cd_axis w hn
  obtain ⟨L,js,_⟩ := am_total w (cd_axis w hj) s
  obtain ⟨S,Kd,_⟩ := am_total w (ad_axis w KV) d
  obtain ⟨_,nL,_⟩ := am_total w rn L
  obtain ⟨_,nS,_⟩ := am_total w rn S
  have LS := bp_sum w (ag_distrib w (an_swap w ZC) jC jZ js) gY
    (ag_distrib w Ud KU Kd KV)
  have mL := bpo_multiple_mul w prime ms (bpo_whole w prime (.inl hj)) (aq_comm w js rs)
  have left := bpo_multiple_mul w prime mL (bpo_whole w prime (.inl hn))
    (aq_comm w nL (am_closed w js rs))
  have right := bpo_multiple_mul w prime mv (bpo_whole w prime hK)
    (am_compose w nd (aq_comm w Kd rd) nS)
  exact bpo_multiple_add w prime hr left right (ag_distrib w LS nL nS nW)

#print axioms bsim_mask_shift
#print axioms bsim_mask_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
