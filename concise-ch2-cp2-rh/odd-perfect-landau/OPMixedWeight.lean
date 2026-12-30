import OPMixedCommon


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


/-- All factors g ≤ u are allowed. For fixed m take k above
    m(3+(m+3)m). If mx exceeded k, division would force both
    v ≤ m and x < 3+(m+3)m. -/
theorem op_mixed_weight {A P' Y B G Z U V D' I E J T F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (hG : rc_count Q e o G)
    (eg : Smaller Q e o e G) (dg : IntrinsicSum Q d G r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A i P')
    (pe : IntrinsicSum Q P' e n) (zz : IntrinsicSum Q z z n)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (hz : rc_count Q e o z)
    (uz : am_mul Q e o u z Z) (uu : IntrinsicSum Q u u U)
    (ll : IntrinsicSum Q U U V) (vr : Within Q e o V r)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j Y)
    (nj : ¬ SameRow Q j o) (hit : CountDvd Q e o Y Z)
    (scan : DivisorRead Q e o Y l b) (rx : rpow_at Q e o r x B)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (gu : Within Q e o g u) (gb : am_mul Q e o g B b)
    (hm : rc_count Q e o m) (me : IntrinsicSum Q m e D')
    (de : IntrinsicSum Q D' e I) (ie : IntrinsicSum Q I e E)
    (em : am_mul Q e o E m J) (tj : IntrinsicSum Q t J T)
    (mt : am_mul Q e o m T F) (fk : Within Q e o F k)
    (mx : am_mul Q e o m x y) : Within Q e o y k := by
  have hx := rpow_count rx
  refine (op_bound w (count_mul w hm hx mx) (rpow_count pow)).resolve_right fun ky => ?_
  have nx : ¬ SameRow Q x o := fun xo => read_no_back w ky
    ⟨k,rpow_count pow,an_swap w ((rc_add_zero w ((am_zero w mx).mpr (.inr xo))).mpr am_refl)⟩
  obtain ⟨L,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨v,c,hv,hc,cx,a,xv,ac⟩ := residue_exists w (rc_succ (rpow_count pow) ke) hx nx
  have vm := op_limit_cancel w hx nx hv hm xv (aq_comm w mx (cd_axis w hx))
    (within_trans w ⟨c,hc,ac⟩ (op_many_succ w ky ke))
  obtain ⟨s,hs,_,xs⟩ := op_mixed_common w two three hr hG eg dg pow first pe zz hu nu hz uz
    uu ll vr hq full nj hit scan rx hg ng gu gb ke hv (aq_comm w xv (cd_axis w hv)) ac hc cx
    hm me de ie em tj vm
  exact read_no_back w ky (within_trans w (op_within_mul w hm ⟨s,hs,xs⟩ mx mt) fk)

#print axioms op_mixed_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
