import OPFaceRealize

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

/-- Equal first readings fix the second by cancellation. Use the
    original unit column for the first generator and the adjoint
    column for the second. Together the generators divide v. -/
theorem op_face_follow (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t)
    (hu : Gaussian Q e o i u) (un : NormAt Q e o u n)
    (hv : Gaussian Q e o i v) (vn : NormAt Q e o v n)
    (left : OPFaceRead Q e o i z u p) (right : OPFaceRead Q e o i z v q)
    (eq : SameRow Q p q) : Divides Q e o i u v := by
  have ie := am_one_right w (turn_axis w hi)
  have one : Whole Q e o e := .inl (count_one w)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  have nn := roc_live w (count_mul w hx hx xx) ae
  have ht := gaussian_star w hi hz zt
  obtain ⟨r,hr,h,uh,hr'⟩ := op_face_read w hi ht hu
  obtain ⟨s,_,b,vb,bs⟩ := op_face_read w hi ht hv
  have pr := op_face_product w hi two hx xx ae dx xi zt hu un left ⟨h,uh,hr'⟩
  have qs := op_face_product w hi two hx xx ae dx xi zt hv vn right ⟨b,vb,bs⟩
  have np : ¬ SameRow Q p o := fun po => nn ((am_zero w pr).mpr (.inl po))
  have rs := (am_cancel w np pr (am_move w qs (am_rev eq) am_refl am_refl)).mpr am_refl
  have hp := op_face_count w hi left
  obtain ⟨g,ug,gp⟩ := left
  obtain ⟨c,vc,cq⟩ := right
  have gc := (op_reflect w hi hx xi zn nn ug.1 vc.1 ug.2.2.1 vc.2.2.1 gp cq).mp
    (cd_move w (cd_self w hp) am_refl eq)
  obtain ⟨j,_,hj,_,_⟩ := am_star_total w (gaussian_axis w uh.1)
  obtain ⟨k,_,bk,_,_⟩ := am_star_total w (gaussian_axis w vb.1)
  have jk := (op_reflect w hi hx xi zn nn (gaussian_star w hi uh.1 hj) (gaussian_star w hi vb.1 bk)
    (divides_star w hi uh.2.2.1 hj (am_star_rev w zt))
    (divides_star w hi vb.2.2.1 bk (am_star_rev w zt))
    (op_face_norm_star w hr' hj) (op_face_norm_star w bs bk)).mp
    (cd_move w (cd_self w hr) am_refl rs)
  have hb := divides_star w hi jk (am_star_rev w hj) (am_star_rev w bk)
  obtain ⟨l,gh,_⟩ := am_total w (gaussian_axis w ug.1) h
  have ul := op_face_pull w hi hz zt zn hu un ug uh gh
  exact divides_trans w hi ul (op_face_pair w hi ug.1 uh.1 (fun _ hw wg wh =>
    op_face_separate w hi two hx xx ae dx xi zt hw (divides_trans w hi wg ug.2.2.1)
      (divides_trans w hi wh uh.2.2.1)) (divides_trans w hi gc vc.2.1) (divides_trans w hi hb vb.2.1) gh)

/-- One reading on the fixed face classifies the points of this
    norm up to a lattice unit. -/
theorem op_face_class (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t)
    (hu : Gaussian Q e o i u) (un : NormAt Q e o u n)
    (hv : Gaussian Q e o i v) (vn : NormAt Q e o v n)
    (left : OPFaceRead Q e o i z u p) (right : OPFaceRead Q e o i z v q) :
    SameRow Q p q ↔ Associate Q e o i u v := by
  constructor
  · intro eq
    obtain ⟨k,hk,uk⟩ := op_face_follow w hi two hx xx ae dx xi zt hu un hv vn left right eq
    have vu := op_face_follow w hi two hx xx ae dx xi zt hv vn hu un right left (am_rev eq)
    have nu : ¬ SameRow Q u o := fun uo => roc_live w (count_mul w hx hx xx) ae ((norm_zero w un).mpr uo)
    exact ⟨k,(reverse_factor w nu hk uk).mp vu,aq_comm w uk (gaussian_axis w hk)⟩
  intro assoc
  obtain ⟨s,hs,sv⟩ := associate_back w assoc
  obtain ⟨r,hr,ru⟩ := assoc
  exact cd_antisymm w
    (op_face_order w hi left right ⟨r,hr.1,aq_comm w ru (gaussian_axis w hu)⟩)
    (op_face_order w hi right left ⟨s,hs.1,aq_comm w sv (gaussian_axis w hv)⟩)

#print axioms op_face_follow
#print axioms op_face_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
