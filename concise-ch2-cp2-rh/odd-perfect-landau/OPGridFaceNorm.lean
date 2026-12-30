import OPGridFaceGap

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

/-- If adding the same count gives two multiples, the initial readings agree. -/
theorem op_grid_face_equal (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xz : IntrinsicSum Q x z a) (yz : IntrinsicSum Q y z b)
    (pa : CountDvd Q e o p a) (pb : CountDvd Q e o p b) : CongruentCount Q e o p x y := by
  obtain ⟨k,hk,pk⟩ := pa
  obtain ⟨l,hl,pl⟩ := pb
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oa := residue_add_multiple w (rc_null am_refl) hp.1 hp.2.1 hk pk (zero a).1
  have ob := residue_add_multiple w (rc_null am_refl) hp.1 hp.2.1 hl pl (zero b).1
  exact op_residue_remove w hp.1 hp.2.1 hx hy xz yz
    (residue_trans w hp.1 (residue_symm oa) ob)

/-- Either choice of sign gives agreement after squaring. -/
theorem op_grid_face_signed_square (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xy : IntrinsicSum Q x y z) (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b)
    (sign : CountDvd Q e o p z ∨ CongruentCount Q e o p x y) :
    CongruentCount Q e o p a b := by
  rcases sign with pz|same
  · have hz := count_add w hx hy xy
    obtain ⟨i,_,prod⟩ := cd_mul w hx hy
    obtain ⟨j,_,zx⟩ := cd_mul w hz hx
    obtain ⟨k,_,zy⟩ := cd_mul w hz hy
    have ai := ad_right w (an_group w) xy xx (aq_comm w prod (cd_axis w hy)) zx
    have bi := ad_right w (an_group w) (an_swap w xy) yy prod zy
    exact op_grid_face_equal w hp (count_mul w hx hx xx) (count_mul w hy hy yy)
      ai bi (cd_trans w pz ⟨x,hx,zx⟩) (cd_trans w pz ⟨y,hy,zy⟩)
  exact residue_mul w hp.1 hp.2.1 same same xx yy

/-- The first face gives x² congruent to r²y². The root turns the
    common value into divisibility of the squared distance. -/
theorem op_grid_face_norm (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hr : rc_count Q e o r)
    (rr : am_mul Q e o r r g) (ge : IntrinsicSum Q g e n) (root : CountDvd Q e o p n)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (gapx : OPGridGap Q a c x) (gapy : OPGridGap Q b d y)
    (xx : am_mul Q e o x x h) (yy : am_mul Q e o y y m) (sum : IntrinsicSum Q h m u)
    (rb : am_mul Q e o r b i) (rd : am_mul Q e o r d j)
    (ai : IntrinsicSum Q a i A) (cj : IntrinsicSum Q c j B)
    (ab : CongruentCount Q e o p A B) : CountDvd Q e o p u := by
  obtain ⟨s,hs,ry⟩ := cd_mul w hr hy
  obtain ⟨t,xs⟩ := (an_group w).reversible.toProbeSum.total x s
  obtain ⟨z,_,ss⟩ := cd_mul w hs hs
  have sign := op_grid_face_gap w hp hr hx hy gapx gapy rb rd ai cj ry xs ab
  have hz := op_grid_face_signed_square w hp hx hs xs xx ss sign
  have hm := count_mul w hy hy yy
  obtain ⟨v,_,nm⟩ := cd_mul w (rc_succ (count_mul w hr hr rr) ge) hm
  have zm := ad_right w (an_group w) ge (aq_quad w ry ry rr yy ss) am_one_left nm
  exact residue_dvd_transport w hp.1 (residue_add_right w hp.1 hp.2.1 (residue_symm hz) hm zm sum)
    (cd_trans w root ⟨m,hm,nm⟩)

#print axioms op_grid_face_equal
#print axioms op_grid_face_signed_square
#print axioms op_grid_face_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
