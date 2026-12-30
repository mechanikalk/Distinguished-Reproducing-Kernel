import BFTrace
import BFTwelve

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- A rational point with live square distance is either the residual
    of contact or agrees with the point at two. -/
theorem bf_short (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h) (qj : am_mul Q e o q j k)
    (aa : am_mul Q e o a a s) (qs : IntrinsicSum Q q s o) (na : ¬ ZRational Q e o a)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y) (pt : FibrePoint Q e o c x y)
    (xr : IntrinsicSum Q x n r) (nr : ¬ SameRow Q r o) (square : BPSquare Q e o r) :
    BPFromContact Q e o c x ∨ BSAgree Q e o a x n := by
  obtain ⟨T,trace,_⟩ := bp_read w kc lc hi hp pn two en rx
  obtain ⟨b,eb,hb⟩ := id trace
  have rb := zr_sub w rx (zr_whole w (.inl (count_one w))) eb
  obtain ⟨d,bb,_⟩ := am_total w (zr_axis w rb) b
  have qd := (hj_trace w kc lc hi hp pn bb en).mp hb
  have test := bc_iff w kc lc hi hp pn two en curve nn qj rx ry pt eb trace
  have root := (bp_filter w kc lc hi hp pn two en curve nn qj rx ry pt xr trace).mpr ⟨nr,square⟩
  exact bf_trace w two en nn qn qj aa qs na eb rb bb qd xr square root test.symm
    (fun _ _ _ _ => bf_second w two prime en nn qn qj)

/-- The ordinate equation supplies the sign and the chord supplies
    both distances. Exactly one distance is a rational square. -/
theorem bf_distance (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o) (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (pt : FibrePoint Q e o c x y) (xr : IntrinsicSum Q x n r) (nr : ¬ SameRow Q r o)
    (rz : ZRational Q e o z) (zt : IntrinsicSum Q z n t) (rm : ZRational Q e o m)
    (third : BPThird Q e o n c m o W x z) (prod : am_mul Q e o r t k) :
    (BPSquare Q e o r ∨ BPSquare Q e o t) ∧ ¬ (BPSquare Q e o r ∧ BPSquare Q e o t) := by
  have rn := zr_whole w (.inl prime.1)
  have rr := zr_add w rx rn xr
  obtain ⟨T,read,all⟩ := bp_read w kc lc hi hp pn two en rx
  obtain ⟨_,weight,yy⟩ := bp_weight w kc lc hi hp pn en curve rx pt xr read
  have pos := (all T read).2.2
  have sign := ro_quot w pos.1 ⟨y,zr_real w ry,yy⟩ pos.2 weight
  obtain ⟨u,v,sq,add,gap⟩ := bf_anchor_sum w two en nn qn Wn xr zt third rm
  refine ⟨bf_first w two prime en nn qn qj rr nr sign (zr_add w rz rn zt) prod sq add gap,?_⟩
  rintro ⟨⟨A,rA,AA⟩,⟨B,rB,BB⟩⟩
  exact (bp_separate w two (an_swap w en) nn qj prod rr).2 ⟨A,B,rA,rB,AA,BB⟩

#print axioms bf_short
#print axioms bf_distance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
