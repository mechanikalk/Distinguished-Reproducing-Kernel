import OPGridThreshold

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Keep the supplied endpoint k throughout the cover construction.
    Only positivity of k enters the strict comparison of powers. -/
theorem op_grid_peak_select {R B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (lm : am_mul Q e o l m R) (tr : am_mul Q e o t R s) (ts : am_mul Q e o t s b)
    (bh : IntrinsicSum Q b e h) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (dk : am_mul Q e o d k i) (fact : OPFact Q e o i B)
    (ha : OPSilent Q e o a) (ab : CountDvd Q e o a B) (hu : am_mul Q e o h k u)
    (cube : rpow_at Q e o a t v) (du : rpow_at Q e o d u p) (pv : Within Q e o p v) :
    ∃ i b a n c y, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ am_mul Q e o d k i ∧
      OPFact Q e o i b ∧ OPSilent Q e o a ∧ CountDvd Q e o a b ∧ am_mul Q e o m k n ∧
      rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ rpow_at Q e o c t y ∧ Smaller Q e o y a ∧
      ∀ x, rc_count Q e o x → (¬ SameRow Q x o) → Within Q e o x n → CountDvd Q e o x c := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨n,hn,mk⟩ := cd_mul w hm hk
  obtain ⟨j,hj,ln⟩ := cd_mul w hl hn
  obtain ⟨x,_,dj,_⟩ := rpow_total w (cd_axis w hd) hj
  obtain ⟨c,hc,nc,cx,all⟩ := op_short_cover w two three four hn (aq_live w mk nm nk) ln dj
  obtain ⟨y,_,ct,_⟩ := rpow_total w (cd_axis w hc) ht
  exact ⟨i,B,a,n,c,y,hk,nk,dk,fact,ha,ab,mk,hc,nc,ct,
    op_cover_cost w two three hk nk lm tr ts bh mk hu ln dj hc cx ct ha.1 cube du pv,all⟩

#print axioms op_grid_peak_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
