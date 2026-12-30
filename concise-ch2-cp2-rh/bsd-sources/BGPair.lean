import BGSource
import BGSum
import BFAnchor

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

/-- Keep both directions of one actual line through the blank
    ordinate. Neither tangent data nor a square test is requested. -/
def BGPair (Q : X → X → Prop) (e o n c W k x U y V r t m R : X) : Prop :=
  BJPoint Q e o c x U ∧ BJPoint Q e o c y V ∧ ¬ SameRow Q x y ∧
  IntrinsicSum Q x n r ∧ IntrinsicSum Q y n t ∧ ¬ SameRow Q r o ∧ ¬ SameRow Q t o ∧
  am_mul Q e o r t k ∧ ZRational Q e o m ∧ am_mul Q e o m m R ∧
  am_mul Q e o m r U ∧ am_mul Q e o m t V ∧
  BJThird Q e o n W o x U y ∧ BJThird Q e o n W o y V x ∧
  ∃ a b, IntrinsicSum Q e a x ∧ IntrinsicSum Q e b y ∧ IntrinsicSum Q a b R

theorem bg_reverse (w : rw_marked Q e o f M D P) (rn : ZRational Q e o n)
    (pair : BGPair Q e o n c W k x U y V r t m R) :
    BGPair Q e o n c W k y V x U t r m R := by
  obtain ⟨pt,other,ne,xr,yt,nr,nt,rt,rm,mm,mr,mt,left,right,a,b,ea,eb,ab⟩ := pair
  exact ⟨other,pt,fun h => ne (am_rev h),yt,xr,nt,nr,
    aq_comm w rt (zr_axis w (zr_add w other.1 rn yt)),rm,mm,mt,mr,right,left,
    b,a,eb,ea,an_swap w ab⟩

theorem bg_anchor (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (pt : BJPoint Q e o c x U) (live : ¬ SameRow Q U o) :
    ∃ y V r t m R, BGPair Q e o n c W k x U y V r t m R := by
  have grp := an_group w
  have one := zr_whole w (.inl (count_one w))
  have rn := zr_add w one one two
  obtain ⟨r,xr⟩ := grp.reversible.toProbeSum.total x n
  have nr := fun h => live ((bp_blank w curve pt.1 pt.2.2 xr).mpr h)
  obtain ⟨m,y,t,rm,ry,line,third,yt,rt⟩ :=
    bp_anchor w kc lc hi hp pn two en curve nn qj Wn pt.1 pt.2.1 pt.2.2 xr nr
  obtain ⟨V,rV,last,onY⟩ := third.2.2.1
  have nk := aq_live w qj (count_prime_three w two (an_swap w en)).2.1
    (aq_live w nn (ri_two_live w two) (ri_two_live w two))
  have nt := fun h => nk ((am_zero w rt).mpr (.inr h))
  have diff := (bp_separate w two (an_swap w en) nn qj rt (zr_add w pt.1 rn xr)).1
  have ne : ¬ SameRow Q x y := fun eq => diff (grp.single ((ag_rows w eq am_refl am_refl).mp xr) yt)
  have wx : ¬ SameRow Q W x := fun eq =>
    nr (grp.single xr ((ag_rows w eq am_refl am_refl).mp Wn))
  have wy : ¬ SameRow Q W y := fun eq =>
    nt (grp.single yt ((ag_rows w eq am_refl am_refl).mp Wn))
  have first : BPLineAt Q e o n m o W o :=
    ⟨o,o,Wn,am_zero_right w (zr_axis w rm),(grp.reversible.toProbeSum.zero (ra_origin w) o).2⟩
  obtain ⟨l,R,wl,ly,mm⟩ := third.1
  obtain ⟨j',wj⟩ := grp.reversible.toProbeSum.total W y
  obtain ⟨a,ea⟩ := grp.reversible.onto e x
  obtain ⟨b,eb⟩ := grp.reversible.onto e y
  exact ⟨y,V,r,t,m,R,pt,⟨ry,rV,onY⟩,ne,xr,yt,nr,nt,rt,rm,mm,
    bp_through w line xr,bp_through w last yt,
    ⟨m,l,R,wl,ly,mm,.inl ⟨wx,o,first,line⟩⟩,
    ⟨m,j',R,wj,bp_swap w wl ly wj,mm,.inl ⟨wy,o,first,last⟩⟩,
    a,b,ea,eb,bg_sum w two Wn ea eb wl ly⟩

#print axioms BGPair
#print axioms bg_reverse
#print axioms bg_anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
