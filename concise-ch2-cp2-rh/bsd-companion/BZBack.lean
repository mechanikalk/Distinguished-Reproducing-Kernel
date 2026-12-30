import BZPair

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

/-- Undo the change of scale on the two distances. Their sum gives
    the same trace quotient in both orders. This constructs the
    two actual points, including the prescribed ordinate difference. -/
theorem bz_back (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k) (qq : IntrinsicSum Q q q l)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (lift : BZLift Q e o A J V B) : BZPair Q e o n c u V B := by
  obtain ⟨m,R,S,b,H,hm,hR,hS,mm,RS,va,prod,sb,mb⟩ := lift
  have ru := zr_axis w hu
  obtain ⟨r,ur⟩ := by_div w ru nu R
  obtain ⟨t,ut⟩ := by_div w ru nu S
  obtain ⟨v,uv⟩ := by_div w ru nu V
  have hr := bp_div w hu hR nu ur
  have ht := bp_div w hu hS nu ut
  have av := zr_axis w (bp_div w hu (zr_mul w hm hm mm) nu uv)
  have grp := an_group w
  obtain ⟨s,rs⟩ := grp.reversible.toProbeSum.total r t
  obtain ⟨ul,sq⟩ := bz_units w two en nn qj qq un qd Ad
  obtain ⟨g,uu,_⟩ := am_total w ru u
  obtain ⟨mul,sum⟩ := bz_transfer w nu ul uu (sq g uu) ur ut uv rs RS
  have rt := mul.mpr prod
  have vl := sum.mpr va
  have hn := rc_succ (count_one w) two
  have rn := zr_whole w (.inl hn)
  have nq := roc_live w hn (an_swap w en)
  have nk := aq_live w qj nq (aq_live w nn (ri_two_live w two) (ri_two_live w two))
  have nr := fun ro => nk ((am_zero w rt).mpr (.inl ro))
  have nt := fun to' => nk ((am_zero w rt).mpr (.inr to'))
  obtain ⟨x,nx⟩ := grp.reversible.onto n r
  obtain ⟨y,ny⟩ := grp.reversible.onto n t
  have rx := zr_sub w hr rn nx
  have ry := zr_sub w ht rn ny
  have xr := an_swap w nx
  have yt := an_swap w ny
  obtain ⟨T,rv,_⟩ := am_total w (zr_axis w hr) v
  obtain ⟨F,tv,_⟩ := am_total w (zr_axis w ht) v
  have read := (bz_trace w kc lc hi hp pn two en nn qj qq rx xr nr av rv rt rs).mpr vl
  have other := (bz_trace w kc lc hi hp pn two en nn qj qq ry yt nt av tv
    (aq_comm w rt (zr_axis w ht)) (an_swap w rs)).mpr vl
  obtain ⟨U,left⟩ := by_meet w kc lc hi hp pn two en cube hu un rx xr nr read rv hm mm uv
  obtain ⟨W,right⟩ := by_meet w kc lc hi hp pn two en cube hu un ry yt nt other tv hm mm uv
  have ne := (bp_separate w two (an_swap w en) nn qj rt hr).1
  refine ⟨m,x,y,U,W,r,t,left,right,fun eq =>
    ne (grp.single ((ag_rows w eq am_refl am_refl).mp xr) yt),mm,?_⟩
  obtain ⟨_,_,_,_,_,_,_,ua,ma⟩ := left
  obtain ⟨_,_,_,_,_,_,_,uf,mf⟩ := right
  have mr := am_move w ma am_refl (am_congr w ua ur am_refl am_refl) am_refl
  have mt := am_move w mf am_refl (am_congr w uf ut am_refl am_refl) am_refl
  exact ag_distrib w sb mt mb mr

/-- Exact image of the two-point measurement, including the exclusion
    of the blank first coordinate. -/
theorem bz_image (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k) (qq : IntrinsicSum Q q q l)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J) :
    BZPair Q e o n c u V B ↔
      ¬ SameRow Q V o ∧ BZDual Q e o A J V B ∧ BPSquare Q e o V := by
  have rn := zr_whole w (.inl (rc_succ (count_one w) two))
  have hd := zr_mul w hu rn un
  have hA := zr_mul w (zr_add w (zr_whole w (.inl (count_one w))) rn en) hd qd
  constructor
  · intro pair
    obtain ⟨nv,lift⟩ := bz_forward w kc lc hi hp pn two en nn qj qq cube hu nu un qd Ad pair
    exact ⟨nv,(bz_lift w two hA nv).mp lift⟩
  rintro ⟨nv,dual,square⟩
  exact bz_back w kc lc hi hp pn two en nn qj qq cube hu nu un qd Ad ((bz_lift w two hA nv).mpr ⟨dual,square⟩)

#print axioms bz_back
#print axioms bz_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
