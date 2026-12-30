import BYReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d g j k l n q r s t u v A H J R S V : X}

/-- Sending two to d sends six to 3d. The same change on
    both factors sends their product twelve to 3d². -/
theorem bz_units (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (qq : IntrinsicSum Q q q l) (un : am_mul Q e o u n d)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J) :
    am_mul Q e o u l A ∧ ∀ g, am_mul Q e o u u g → am_mul Q e o g k J := by
  have rn := ad_axis w nn
  have nq := (ri_double w two).mpr qq
  have qn := aq_comm w nq (an_sum_axis w am_unit rn en)
  have ul := bhc_assoc w un nq (aq_comm w qd (am_closed w un rn))
  have ln := am_compose w qn nn qj
  exact ⟨ul,fun _ uu => aq_quad w ul un uu ln Ad⟩

/-- Scaling both distances by a live row preserves and reflects the
    two tests. The product uses the square of the scale, and the
    sum uses the scale itself. -/
theorem bz_transfer (w : rw_marked Q e o f M D P)
    (nu : ¬ SameRow Q u o) (ul : am_mul Q e o u l A)
    (uu : am_mul Q e o u u g) (gk : am_mul Q e o g k J)
    (ur : am_mul Q e o u r R) (ut : am_mul Q e o u t S)
    (uv : am_mul Q e o u v V) (rs : IntrinsicSum Q r t s) (RS : IntrinsicSum Q R S H) :
    (am_mul Q e o r t k ↔ am_mul Q e o R S J) ∧
    (IntrinsicSum Q v l s ↔ IntrinsicSum Q V A H) := by
  obtain ⟨_,us,_⟩ := am_total w (ad_axis w uu) s
  have uh := am_move w us am_refl am_refl ((an_group w).single (ag_distrib w rs ur ut us) RS)
  obtain ⟨i,ri,_,_,_,iu,_⟩ := am_inverse w (ad_axis w uu) nu
  obtain ⟨_,ii,_⟩ := am_total w ri i
  have hg := aq_quad w iu iu ii uu am_one_left
  have back {x y : X} (xy : am_mul Q e o u x y) : am_mul Q e o i y x :=
    bhc_assoc w iu xy am_one_left
  exact ⟨⟨fun rt => aq_quad w uu rt ur ut gk,
    fun prod => aq_quad w ii prod (back ur) (back ut) (bhc_assoc w hg gk am_one_left)⟩,
    ⟨fun vl => ag_distrib w vl uv ul uh,
      fun sum => ag_distrib w sum (back uv) (back ul) (back uh)⟩⟩

#print axioms bz_units
#print axioms bz_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
