import AbcSpanGap
import AbcSpanPower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Two d-th powers between b and c. Their bases are g steps apart.
    The allowance h is measured per step, with the same g in both tests. -/
def AbcPowerSpan (Q : X → X → Prop) (e o a b c d h : X) : Prop :=
  ∃ p q g x y t, rc_count Q e o p ∧ rc_count Q e o g ∧ (¬ SameRow Q g o) ∧
    IntrinsicSum Q p g q ∧ rpow_at Q e o p d x ∧ rpow_at Q e o q d y ∧
    Within Q e o b x ∧ Within Q e o y c ∧ am_mul Q e o g h t ∧ Within Q e o a t

/-- From gc ≤ qa ≤ qgh, cancel g and compare q^d with c.
    No condition on the prime images enters this step. -/
theorem abc_span_bound (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (ab : IntrinsicSum Q a b c) (nc : ¬ SameRow Q c o)
    (hh : rc_count Q e o h) (hl : rc_count Q e o l) (ld : IntrinsicSum Q l e d)
    (span : AbcPowerSpan Q e o a b c d h)
    (cl : rpow_at Q e o c l u) (hd : rpow_at Q e o h d v) : Within Q e o u v := by
  obtain ⟨p,q,g,x,y,t,hp,hg,ng,pg,px,qy,bx,yc,gh,at'⟩ := span
  have hc := count_add w ha hb ab
  have hq := count_add w hp hg pg
  have ht := count_mul w hg hh gh
  obtain ⟨z,_,qa⟩ := cd_mul w hq ha
  obtain ⟨r,_,gc⟩ := cd_mul w hg hc
  have rz := abc_span_gap w ha hb ab hp hq hg pg hl ld px qy bx yc qa gc
  obtain ⟨s,hs,qh⟩ := cd_mul w hq hh
  obtain ⟨m,_,qt⟩ := cd_mul w hq ht
  obtain ⟨j,_,gq⟩ := cd_mul w hg hq
  have gs := az_exchange w (aq_comm w gq (cd_axis w hq)) gq gh qh qt
  have zm := abc_mul_mono w hq ht (abc_within_self w q) at' qa qt
  have cs := (abc_order w hc hs).resolve_right fun sc =>
    read_no_back w ((abc_dilate w hs hc hg ng gs gc).mp sc) (within_trans w rz zm)
  exact abc_span_power w hh hc nc hq hl ld qy yc qh cs cl hd

#print axioms AbcPowerSpan
#print axioms abc_span_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
