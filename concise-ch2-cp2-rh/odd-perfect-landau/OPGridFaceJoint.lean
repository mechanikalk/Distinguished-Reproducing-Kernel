import OPGridFaceNorm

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
variable {A B C E : X}

/-- With both readings the two signs agree. In each orientation
    x and r²x have the same remainder, so p divides 2x. -/
theorem op_grid_face_joint (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e v) (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o p v)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r g)
    (ge : IntrinsicSum Q g e n) (root : CountDvd Q e o p n)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ry : am_mul Q e o r y s) (rx : am_mul Q e o r x z)
    (xs : IntrinsicSum Q x s t) (yz : IntrinsicSum Q y z l)
    (both : (CountDvd Q e o p t ∧ CountDvd Q e o p l) ∨
      (CongruentCount Q e o p x s ∧ CongruentCount Q e o p y z)) : CountDvd Q e o p x := by
  have hz := count_mul w hr hx rx
  obtain ⟨j,hj,rz⟩ := cd_mul w hr hz
  have same : CongruentCount Q e o p x j := by
    rcases both with ⟨pt,pl⟩|⟨first,second⟩
    · obtain ⟨k,_,lr⟩ := cd_mul w (count_add w hy hz yz) hr
      have sj := ag_distrib w yz ry rz (aq_comm w lr (cd_axis w hr))
      exact op_grid_face_equal w hp hx hj xs (an_swap w sj) pt (cd_trans w pl ⟨r,hr,lr⟩)
    exact residue_trans w hp.1 first (residue_mul_right w hp.1 hp.2.1 second hr
      (aq_comm w ry (cd_axis w hy)) (aq_comm w rz (cd_axis w hz)))
  have hv := rc_succ (count_one w) two
  obtain ⟨i,_,vx⟩ := cd_mul w hv hx
  obtain ⟨m,_,nx⟩ := cd_mul w (rc_succ (count_mul w hr hr rr) ge) hx
  have xx := ad_right w (an_group w) two am_one_left am_one_left vx
  have jx := ad_right w (an_group w) ge (am_compose w rr rx rz) am_one_left nx
  have mi := residue_add_right w hp.1 hp.2.1 (residue_symm same) hx jx xx
  exact (count_euclid w hp hv hx vx
    (residue_dvd_transport w hp.1 mi (cd_trans w root ⟨x,hx,nx⟩))).resolve_left odd

/-- Read both faces with the same two orientations. -/
theorem op_grid_face_coordinate (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e v) (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o p v)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r g)
    (ge : IntrinsicSum Q g e n) (root : CountDvd Q e o p n)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (gapx : OPGridGap Q a c x) (gapy : OPGridGap Q b d y)
    (rb : am_mul Q e o r b i) (rd : am_mul Q e o r d j)
    (ai : IntrinsicSum Q a i A) (cj : IntrinsicSum Q c j B)
    (ra : am_mul Q e o r a k) (rc : am_mul Q e o r c l)
    (bk : IntrinsicSum Q b k C) (dl : IntrinsicSum Q d l E)
    (ab : CongruentCount Q e o p A B) (ce : CongruentCount Q e o p C E) :
    CountDvd Q e o p x := by
  obtain ⟨s,_,ry⟩ := cd_mul w hr hy
  obtain ⟨z,_,rx⟩ := cd_mul w hr hx
  obtain ⟨t,xs⟩ := (an_group w).reversible.toProbeSum.total x s
  obtain ⟨m,yz⟩ := (an_group w).reversible.toProbeSum.total y z
  apply op_grid_face_joint w two hp odd hr rr ge root hx hy ry rx xs yz
  rcases gapx with ax|cx
  · rcases gapy with by'|dy
    · exact .inl ⟨op_grid_face_same w hp hr hx hy ax by' rb rd ai cj ry xs ab,
        op_grid_face_same w hp hr hy hx by' ax ra rc bk dl rx yz ce⟩
    exact .inr ⟨op_grid_face_cross w hp hr hx hy ax dy rb rd ai cj ry ab,
      op_grid_face_cross w hp hr hy hx dy ax rc ra dl bk rx (residue_symm ce)⟩
  rcases gapy with by'|dy
  · exact .inr ⟨op_grid_face_cross w hp hr hx hy cx by' rd rb cj ai ry (residue_symm ab),
      op_grid_face_cross w hp hr hy hx by' cx ra rc bk dl rx ce⟩
  exact .inl ⟨op_grid_face_same w hp hr hx hy cx dy rd rb cj ai ry xs (residue_symm ab),
    op_grid_face_same w hp hr hy hx dy cx rc ra dl bk rx yz (residue_symm ce)⟩

#print axioms op_grid_face_joint
#print axioms op_grid_face_coordinate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
