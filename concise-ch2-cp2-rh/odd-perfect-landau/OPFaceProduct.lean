import OPFaceRead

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

/-- Pull the product of the two faces back to the two common
    generators, keeping the test point fixed throughout. -/
theorem op_face_pull (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hz : Gaussian Q e o i z) (zt : am_star Q e o z t)
    (zn : NormAt Q e o z n) (hu : Gaussian Q e o i u) (un : NormAt Q e o u n)
    (first : CommonGenerator Q e o i u z g) (second : CommonGenerator Q e o i u t h)
    (gh : am_mul Q e o g h v) : Divides Q e o i u v := by
  obtain ⟨s,zs,prod⟩ := zn
  have ht := gaussian_star w hi hz zt
  have zt' := am_move w prod am_refl (am_star_congr w zs zt am_refl) am_refl
  obtain ⟨k,uk,m⟩ := un
  obtain ⟨b,tg,_⟩ := am_total w (gaussian_axis w ht) g
  have ub := op_pull w hi first ht (aq_comm w zt' (gaussian_axis w ht))
    ⟨k,gaussian_star w hi hu uk,m⟩ tg
  exact op_pull w hi second first.1 (aq_comm w tg (gaussian_axis w first.1)) ub gh

/-- For even x the two common generators also divide the point
    jointly. Their norms recover the two complementary factors. -/
theorem op_face_product (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t)
    (hu : Gaussian Q e o i u) (un : NormAt Q e o u n)
    (left : OPFaceRead Q e o i z u p) (right : OPFaceRead Q e o i t u q) :
    am_mul Q e o p q n := by
  have one : Whole Q e o e := .inl (count_one w)
  have ie := am_one_right w (turn_axis w hi)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  obtain ⟨g,first,gp⟩ := left
  obtain ⟨h,second,hq⟩ := right
  obtain ⟨v,gh,_⟩ := am_total w (gaussian_axis w first.1) h
  obtain ⟨m,vm,_⟩ := gaussian_norm w hi (gaussian_mul w hi first.1 second.1 gh)
  have uv := op_face_pull w hi hz zt zn hu un first second gh
  have vu := op_face_pair w hi first.1 second.1 (fun _ hc cg ch =>
    op_face_separate w hi two hx xx ae dx xi zt hc (divides_trans w hi cg first.2.2.1)
      (divides_trans w hi ch second.2.2.1)) first.2.1 second.2.1 gh
  have mn := cd_antisymm w (op_norm_dvd w hi vu vm un) (op_norm_dvd w hi uv un vm)
  exact norm_mul w gp hq gh (row_norm_transport w vm mn)

#print axioms op_face_pull
#print axioms op_face_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
