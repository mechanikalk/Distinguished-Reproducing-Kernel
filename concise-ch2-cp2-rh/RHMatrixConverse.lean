import RHTraceMatrix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f u h v g a d : X}

/-- If the square acts by minus the determinant, both entries of the
    first row annihilate the trace. A nonzero determinant prevents them
    from vanishing together. -/
theorem matrix_converse (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (live : ¬ SameRow Q d o) (area : Area Q e o u h v g d) (neg : IntrinsicSum Q d a o)
    (first : MatrixPair Q e o u h v g u h a o)
    (second : MatrixPair Q e o u h v g v g o a) : IntrinsicSum Q u g o := by
  obtain ⟨_,_,ug,vh,old⟩ := area
  obtain ⟨_,_,uu,hv,top⟩ := first.1
  obtain ⟨_,_,vu,gv,right⟩ := second.1
  have left := (ag_rows w am_refl
    (am_congr w hv (aq_comm w vh rh) am_refl am_refl) am_refl).mp top
  have zero := az_rotate w left old (an_swap w neg)
  obtain ⟨t,_,sum,_⟩ := ah_sum w ru rg
  obtain ⟨_,ut,_⟩ := am_total w ru t
  obtain ⟨_,vt,_⟩ := am_total w rv t
  have group := an_group w
  have uz := (am_zero w ut).mp (group.single (ag_distrib w sum uu ug ut) zero)
  have vz := (am_zero w vt).mp (group.single (ag_distrib w sum vu (aq_comm w gv rv) vt) right)
  have tz : SameRow Q t o := by
    refine uz.elim ?_ id
    intro uo
    apply vz.resolve_left
    intro vo
    have left' := (am_zero w vh).mpr (.inl vo)
    have right' := (am_zero w ug).mpr (.inl uo)
    have od := (ag_rows w left' am_refl right').mp old
    exact live (group.cancel od (group.reversible.toProbeSum.zero (ra_origin w) o).1 am_refl)
  exact (ag_rows w am_refl am_refl tz).mp sum

#print axioms matrix_converse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
