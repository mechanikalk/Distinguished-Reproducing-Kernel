import BFTraceSign

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b j k n q r B C H R : X}

/-- Double both factors of the gap. Their product is twelve and their
    difference is 4b. Since r = b + 3 is a square, so is 4r. -/
theorem bf_trace_twelve (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (br : IntrinsicSum Q b q r) (bB : IntrinsicSum Q b B H) (bC : IntrinsicSum Q b C B)
    (CH : am_mul Q e o C H q) (rH : Aligned Q e H)
    (HH : IntrinsicSum Q H H R) (square : BPSquare Q e o r) :
    ∃ t u v, am_mul Q e o R t k ∧ BPSquare Q e o u ∧
      IntrinsicSum Q R k v ∧ IntrinsicSum Q u t v := by
  have add := (an_group w).reversible.toProbeSum.total
  have rn := ad_axis w nn
  have rj := am_closed w nn rn
  obtain ⟨t,CC⟩ := add C C
  have nH := (ri_double w two).mpr HH
  have nC := (ri_double w two).mpr CC
  have Rt := aq_quad w nn (aq_comm w CH rH) nH nC (aq_comm w qj rj)
  obtain ⟨g,bb⟩ := add b b
  obtain ⟨l,gg⟩ := add g g
  have gC := defect_assoc w bb bC bB
  have lt := bp_grid w gC gC HH gg CC
  have jb := am_compose w nn ((ri_double w two).mpr bb) ((ri_double w two).mpr gg)
  obtain ⟨u,jr,_⟩ := am_total w rj r
  have lk := ag_distrib w br jb (aq_comm w qj rj) jr
  obtain ⟨v,Rk⟩ := add R k
  obtain ⟨y,ry,yy⟩ := square
  obtain ⟨m,ny,_⟩ := am_total w rn y
  have rat := zr_whole w (.inl (rc_succ (count_one w) two))
  exact ⟨t,u,v,Rt,⟨m,zr_mul w rat ry ny,rr_square_product w nn yy ny jr⟩,
    Rk,bp_swap w lt Rk lk⟩

#print axioms bf_trace_twelve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
