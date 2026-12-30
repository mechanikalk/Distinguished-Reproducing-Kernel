import BRPair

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}


/-- The varying test recovers both the zero and the actual chord
    at a prescribed slope. The recovered slope is necessarily live. -/
theorem br_scan (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k) (qq : IntrinsicSum Q q q l)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (rx : ZRational Q e o x) (xr : IntrinsicSum Q x n r) (nr : ¬ SameRow Q r o)
    (seq : HVSequence Q e o i p C) (rs : Aligned Q e s)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o)
    (rb : Aligned Q e b) (nb : ¬ SameRow Q b o) :
    BRScan Q e o n k u C s a b x r m ↔
      BSDOrderOne Q o C s ∧ ¬ SameRow Q m o ∧ ∃ U, BYChord Q e o n c u x U r m := by
  constructor
  · rintro ⟨hm,y,t,v,R,ry,yt,ne,rt,fit,uv,mm⟩
    obtain ⟨order,nv,T,read,rv⟩ := br_pair w kc lc hi hp pn two en nn qj qq rx ry xr yt ne rt
      seq rs ra na rb nb fit
    exact ⟨order,fun mo => aq_live w uv nu nv ((am_zero w mm).mpr (.inl mo)),
      by_meet w kc lc hi hp pn two en cube hu un rx xr nr read rv hm mm uv⟩
  rintro ⟨order,_,U,chord⟩
  obtain ⟨y,V,t,R,v,right,ne,rt,mm,uv,law⟩ := by_turn w kc lc hi hp pn two en nn qj cube hu nu un chord
  obtain ⟨_,_,_,_,_,_,pt,ur,mt⟩ := chord
  have rr := zr_add w rx (zr_whole w (.inl (rc_succ (count_one w) two))) xr
  have hb := zr_mul w hu rr ur
  have hm := bp_div w hb pt.2.1 (aq_live w ur nu nr) (aq_comm w mt (zr_axis w hb))
  exact ⟨hm,y,t,v,R,right.1,right.2.1,ne,rt,(law C seq s a b rs ra na rb nb).mpr order,uv,mm⟩

#print axioms br_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
