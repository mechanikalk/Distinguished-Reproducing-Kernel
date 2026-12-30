import BRMove
import BRSeed
import BRMember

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


/-- One curve, one graph, two tests. The point at three times
    the parameter already escapes despite both failed fixed tests. -/
def BRSeven (Q : X → X → Prop) (e o i p n q j k l : X) : Prop :=
  ∃ d c u A B t Y J x r, IntrinsicSum Q l e d ∧ hs_cube Q e o d c ∧ am_mul Q e o u n d ∧
    am_mul Q e o q d A ∧ IntrinsicSum Q A d B ∧ am_mul Q e o d d t ∧ am_mul Q e o n t Y ∧
    am_mul Q e o A d J ∧ am_mul Q e o u x A ∧ IntrinsicSum Q x n r ∧
    BJPoint Q e o c A Y ∧ BROdd Q e o n A ∧ BRRun Q e o A Y c ∧
    (¬ ∃ Z, BJPoint Q e o c d Z) ∧ ¬ BZClass Q e o A J n ∧
    (∃ C, HVSequence Q e o i p C) ∧
    ∀ C, HVSequence Q e o i p C → ∃ s, IntrinsicSum Q q s o ∧ BSDOrderOne Q o C s ∧
      ∀ a b, Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → ¬ SameRow Q b o →
        (¬ ∃ m, BRRead Q e o n q j u C s a b m) ∧
        ∃ m, BRScan Q e o n k u C s a b x r m ∧ am_mul Q e o m B Y

theorem br_seven (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j) (qq : IntrinsicSum Q q q l)
    (le : IntrinsicSum Q l e d) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (cube : hs_cube Q e o d c) (un : am_mul Q e o u n d) (qd : am_mul Q e o q d A)
    (AJ : am_mul Q e o A d J)
    (member : BRMember Q e o i p n q j d c V u F A J)
    (law : BZLaw Q e o n q d c u A J)
    (move : ∀ a b, ZRational Q e o a → IntrinsicSum Q a d b →
      ¬ SameRow Q b o → BRMove Q e o i p n k c u a b)
    (existsC : ∃ C, HVSequence Q e o i p C)
    (orders : ∀ C, HVSequence Q e o i p C →
      ∃ s, IntrinsicSum Q q s o ∧ BSDOrderOne Q o C s) :
    BRSeven Q e o i p n q j k l := by
  have he := count_one w
  have hq := count_add w he prime.1 en
  have oe := bp_odd_one w prime
  have od : ¬ BPEven Q e o n d := fun ev =>
    oe (bp_even_diff w ev ⟨q,.inl hq,(ri_double w two).mpr qq⟩ (an_swap w le))
  have oq : ¬ BPEven Q e o n q := fun ev =>
    oe (bp_even_diff w ev ⟨e,.inl he,am_one_right w (cd_axis w prime.1)⟩ en)
  have odd : BROdd Q e o n A := ⟨e,A,.inl he,am_one_live w,am_one_left,.inl (count_mul w hq hd qd),
    bp_odd_product w prime (.inl hq) (.inl hd) oq od qd⟩
  have no := fun div => od (bhc_signed div)
  have noGen : ¬ ∃ Y, BHOne Q e o d Y c V := fun hit =>
    bz_odd w prime hd no nd ⟨e,⟨e,zr_whole w (.inl he),am_one_left⟩,
      am_one_right w (cd_axis w hd)⟩ (member.2.1.mp hit)
  obtain ⟨t,dd,_⟩ := am_total w (cd_axis w hd) d
  obtain ⟨Y,nt,_⟩ := am_total w (cd_axis w prime.1) t
  have pt := br_seed w two prime en nn qq le cube qd dd nt
  obtain ⟨B,jd,_⟩ := am_total w (am_closed w nn (ad_axis w nn)) d
  have nB := aq_live w jd (aq_live w nn prime.2.1 prime.2.1) nd
  have Ad := ad_right w (an_group w) (an_swap w (az_rotate w two en ((ri_double w two).mp nn))) qd am_one_left jd
  obtain ⟨x,r,_,ux,xr,_,run,test⟩ := move A B pt.1 Ad nB
  have rB := zr_add w pt.1 (zr_whole w (.inl hd)) Ad
  obtain ⟨m,Bm⟩ := by_div w (zr_axis w rB) nB Y
  have mB := aq_comm w Bm (zr_axis w (bp_div w rB pt.2.1 nB Bm))
  refine ⟨d,c,u,A,B,t,Y,J,x,r,le,cube,un,qd,Ad,dd,nt,AJ,ux,xr,pt,odd,(run Y pt).2 odd,
    ?_,fun extra => no (law.2.2.2 extra),existsC,?_⟩
  · rintro ⟨Z,hit⟩
    exact noGen ⟨Z,(member.1.2.2 Z).1.mp hit⟩
  intro C seq
  obtain ⟨s,qs,order⟩ := orders C seq
  have rs := az_diff_axis w (cd_axis w hq) (am_null w) qs
  refine ⟨s,qs,order,?_⟩
  intro a b ra na rb nb
  have fixed := member.2.2 C seq s a b rs ra na rb nb
  have scan := (test C seq s a b rs ra na rb nb).1 m
  exact ⟨fun yes => noGen (fixed.mp yes).2,m,scan.mpr ⟨order,Y,pt,mB⟩,mB⟩

#print axioms BRSeven
#print axioms br_seven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
