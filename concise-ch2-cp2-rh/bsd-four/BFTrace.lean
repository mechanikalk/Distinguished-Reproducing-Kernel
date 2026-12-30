import BFCandidates
import BFTraceTwelve
import BFTraceFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h j k n q r s x T : X}

/-- At a square distance, apply the second comparison with twelve
    to 2(b + B). A square supplies the contact witness. A multiple
    of six by a square gives the class of the point (2,4). -/
theorem bf_trace (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h) (qj : am_mul Q e o q j k)
    (aa : am_mul Q e o a a s) (qs : IntrinsicSum Q q s o) (na : ¬ ZRational Q e o a)
    (eb : IntrinsicSum Q e b x) (rb : ZRational Q e o b) (bb : am_mul Q e o b b d)
    (qd : IntrinsicSum Q q d T) (xr : IntrinsicSum Q x n r)
    (square : BPSquare Q e o r) (trace : BPSquare Q e o T)
    (test : BCSecond Q e o b T ↔ BPFromContact Q e o c x)
    (classify : ∀ R t u v, ZRational Q e o R → ¬ SameRow Q R o → ro_real_square Q e o R →
      am_mul Q e o R t k → BPSquare Q e o u → IntrinsicSum Q R k v → IntrinsicSum Q u t v →
      BPSquare Q e o R ∨ BFBy Q e o h R) :
    BPFromContact Q e o c x ∨ BSAgree Q e o a x n := by
  have pos := ro_unit w
  have pq := ro_rise w (ro_add w pos.1 pos.1 two) pos (an_swap w en)
  obtain ⟨B,H,C,rB,BB,bB,bC,CH,pH⟩ := bf_trace_sign w pq rb bb qd trace
  have rH := zr_add w rb rB bB
  obtain ⟨R,HH⟩ := (an_group w).reversible.toProbeSum.total H H
  have pR := ro_rise w pH.1 pH HH
  have br := az_rotate w (an_swap w eb) en xr
  obtain ⟨t,u,v,Rt,sq,Rk,ut⟩ :=
    bf_trace_twelve w two nn qj br bB bC CH (zr_axis w rH) HH square
  rcases classify R t u v (zr_add w rH rH HH) pR.2 pR.1 Rt sq Rk ut with yes|six
  · exact .inl (test.mp ⟨B,H,R,rB,BB,bB,HH,yes⟩)
  have one := zr_whole w (.inl (count_one w))
  have rn := zr_add w one one two
  have rq := zr_add w one rn en
  have nh := aq_live w qn pq.2 (ri_two_live w two)
  have qq := (ri_double w two).mp (aq_comm w qn (ad_axis w nn))
  exact .inr (bf_trace_agree w aa (zr_neg w rq qs) na (zr_mul w rq rn qn) nh pR.2 six
    (bf_trace_factor w aa qs eb (zr_axis w rb) bB bC CH rH HH)
    (bf_trace_factor w aa qs two am_unit en two am_one_left rq qq))

#print axioms bf_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
