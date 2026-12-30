import RHSixClass
import BPContact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d t u v x y : X}

/-- The equal sums give y = v + a and x = v + d. Expanding xy
    and uv at the common term xv leaves exactly the product ad. -/
theorem bd_factor (w : rw_marked Q e o f M D P)
    (pair : SixthPair Q e o x y) (add : IntrinsicSum Q u v e)
    (prod : am_mul Q e o u v b) (left : IntrinsicSum Q x a u)
    (right : IntrinsicSum Q y d u) :
    am_mul Q e o a d t ↔ IntrinsicSum Q b t e := by
  have grp := an_group w
  have va := az_difference w add pair.2.1 left
  have vd := az_difference w add (an_swap w pair.2.1) right
  have rx := ad_axis w pair.2.2
  have ra := az_diff_axis w rx (ad_axis w prod) left
  obtain ⟨_,xv,_⟩ := am_total w rx v
  obtain ⟨_,av,_⟩ := am_total w ra v
  obtain ⟨_,ax,_⟩ := am_total w ra x
  have first := ad_right w grp left xv av prod
  have full := ag_distrib w va xv (aq_comm w ax rx) pair.2.2
  have gap : ∀ z, am_mul Q e o a d z → IntrinsicSum Q b z e :=
    fun _ ad => defect_assoc w first (ag_distrib w vd av ad ax) full
  refine ⟨gap t,?_⟩
  intro bt
  obtain ⟨z,ad,_⟩ := am_total w ra d
  exact am_move w ad am_refl am_refl (grp.cancel (gap z ad) bt am_refl)

#print axioms bd_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
