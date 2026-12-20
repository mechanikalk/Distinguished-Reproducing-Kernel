import OPFacePair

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

/-- Read the norm of a common generator against one chosen
    face. No representative of an associate class is selected. -/
def OPFaceRead (Q : X → X → Prop) (e o i z u p : X) : Prop :=
  ∃ g, CommonGenerator Q e o i u z g ∧ NormAt Q e o g p

theorem op_face_read (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hz : Gaussian Q e o i z) (hu : Gaussian Q e o i u) :
    ∃ p, rc_count Q e o p ∧ OPFaceRead Q e o i z u p := by
  obtain ⟨g,gen⟩ := row_euclidean_generator w hi hu hz
  obtain ⟨p,gp,hp⟩ := gaussian_norm w hi gen.1
  exact ⟨p,hp,g,gen,gp⟩

theorem op_face_count (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (read : OPFaceRead Q e o i z u p) : rc_count Q e o p := by
  obtain ⟨g,gen,gp⟩ := read
  obtain ⟨s,gs,hs⟩ := gaussian_norm w hi gen.1
  exact count_move w hs (norm_unique w gs gp)

theorem op_face_norm_star (w : rw_marked Q e o f M D P)
    (zn : NormAt Q e o z n) (zt : am_star Q e o z t) : NormAt Q e o t n := by
  obtain ⟨s,zs,prod⟩ := zn
  have zt' := am_move w prod am_refl (am_star_congr w zs zt am_refl) am_refl
  exact ⟨z,am_star_rev w zt,aq_comm w zt' (am_star_axis w (am_star_rev w zt))⟩

/-- Enlarging the point under divisibility can only enlarge
    the common divisor. This includes changing its generator. -/
theorem op_face_order (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (first : OPFaceRead Q e o i z u p) (second : OPFaceRead Q e o i z v q)
    (uv : Divides Q e o i u v) : CountDvd Q e o p q := by
  obtain ⟨g,a,gp⟩ := first
  obtain ⟨h,b,hq⟩ := second
  exact op_norm_dvd w hi (common_greatest w hi b (divides_trans w hi a.2.1 uv) a.2.2.1) gp hq

#print axioms OPFaceRead
#print axioms op_face_read
#print axioms op_face_count
#print axioms op_face_norm_star
#print axioms op_face_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
