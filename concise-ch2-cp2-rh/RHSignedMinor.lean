import Geometry

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d g h i j k l m n r s u v c x y z : X}
variable {sign : Bool} {a' b' d' m' n' : X}

/-- Reassociate a sum while retaining the name of its result. -/
theorem defect_assoc (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b x) (bc : IntrinsicSum Q b c y) (ay : IntrinsicSum Q a y z) :
    IntrinsicSum Q x c z :=
  an_swap w (az_rotate w (an_swap w bc) (an_swap w ab) (an_swap w ay))

/-- Applying the same sign to both factors preserves their product. -/
theorem signed_product_cancel (w : rw_marked Q e o f M D P)
    (rn : Aligned Q e n) (rm : Aligned Q e m) (nm : am_mul Q e o n m g)
    (nn : hs_sign Q o sign n n') (mm : hs_sign Q o sign m m') :
    am_mul Q e o n' m' g := by
  have rm' := hs_sign_axis w rm mm
  obtain ⟨_,left,_⟩ := am_total w rn m'
  obtain ⟨_,right,_⟩ := am_total w (hs_sign_axis w rn nn) m'
  have first := hs_sign_scale w mm nm left
  have second := hs_sign_scale w nn (aq_comm w left rm') (aq_comm w right rm')
  exact am_move w right am_refl am_refl (hs_sign_unique w second (hs_reverse_sign w first) am_refl)

/-- Group the unit with the product in (1+n)(1+m). -/
theorem minor_expand (w : rw_marked Q e o f M D P)
    (nm : am_mul Q e o n m g) (sum : IntrinsicSum Q n m u)
    (en : IntrinsicSum Q e n i) (em : IntrinsicSum Q e m j)
    (ij : am_mul Q e o i j r) (eg : IntrinsicSum Q e g h) :
    IntrinsicSum Q h u r := by
  have rn := ad_axis w nm
  obtain ⟨_,nj,_⟩ := am_total w rn j
  have ng := ag_distrib w em (am_one_right w rn) nm nj
  have row := ad_right w (an_group w) en am_one_left nj ij
  exact raq_medial w em (an_swap w ng) eg (an_swap w sum) row

#print axioms defect_assoc
#print axioms signed_product_cancel
#print axioms minor_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
