import BFCandidates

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

/-- Multiply both rational roots by the product of their denominators.
    The clearing factor and the cleared sum are both signed norms. -/
theorem bf_norm_clear (w : rw_marked Q e o f M D P)
    (sa : BPSquare Q e o a) (sb : BPSquare Q e o b) (ab : IntrinsicSum Q a b x) :
    ∃ d s, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ SignedSquares Q e o d ∧
      rc_count Q e o s ∧ SignedSquares Q e o s ∧ am_mul Q e o d x s := by
  obtain ⟨u,⟨p,i,hp,np,hi,pu⟩,uu⟩ := sa
  obtain ⟨v,⟨q,j,hq,nq,hj,qv⟩,vv⟩ := sb
  obtain ⟨l,hl,pq⟩ := cd_mul w hp hq
  obtain ⟨d,hd,ll⟩ := cd_mul w hl hl
  have nl := aq_live w pq np nq
  obtain ⟨m,qi,_⟩ := am_total w (cd_axis w hq) i
  obtain ⟨n,pj,_⟩ := am_total w (cd_axis w hp) j
  have hm := whole_mul w (.inl hq) hi qi
  have hn := whole_mul w (.inl hp) hj pj
  have lu := am_compose w (aq_comm w pq (cd_axis w hq)) pu qi
  have lv := am_compose w pq qv pj
  obtain ⟨r,mm,_⟩ := am_total w (am_star_axis w (whole_real w hm)) m
  obtain ⟨t,nn,_⟩ := am_total w (am_star_axis w (whole_real w hn)) n
  obtain ⟨s,dx,_⟩ := am_total w (cd_axis w hd) x
  have rt := ag_distrib w ab (aq_quad w lu lu ll uu mm) (aq_quad w lv lv ll vv nn) dx
  exact ⟨d,s,hd,aq_live w ll nl nl,signed_squares_square w hl ll,
    count_add w (whole_square w hm mm) (whole_square w hn nn) rt,⟨m,n,r,t,hm,hn,mm,nn,rt⟩,dx⟩

/-- Put the two sums over one common square denominator. The same
    descent at three now applies to their signed integer readings. -/
theorem bf_norm_descent (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (sa : BPSquare Q e o a) (sb : BPSquare Q e o b) (ab : IntrinsicSum Q a b x)
    (sc : BPSquare Q e o c) (sd : BPSquare Q e o d) (cd : IntrinsicSum Q c d y)
    (nx : ¬ SameRow Q x o) (qx : am_mul Q e o q x y) : False := by
  obtain ⟨p,s,hp,np,sp,hs,ss,px⟩ := bf_norm_clear w sa sb ab
  obtain ⟨l,t,hl,nl,sl,_,st,ly⟩ := bf_norm_clear w sc sd cd
  obtain ⟨u,_,lp⟩ := cd_mul w hl hp
  obtain ⟨v,hv,ls⟩ := cd_mul w hl hs
  obtain ⟨_,pt,_⟩ := am_total w (cd_axis w hp) t
  have ux := am_compose w lp px ls
  have uy := am_compose w (aq_comm w lp (cd_axis w hp)) ly pt
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨_,four⟩ := (an_group w).reversible.toProbeSum.total q e
  have three := an_swap w en
  exact bp_norm_descent w hi (count_prime_three w two three)
    (gaussian_prime_three w hi two three four) hv (aq_live w ux (aq_live w lp nl np) nx)
    (signed_squares_mul w sl ss ls) (raq_cross w ux qx uy) (signed_squares_mul w sp st pt)

#print axioms bf_norm_clear
#print axioms bf_norm_descent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
