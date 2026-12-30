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
variable {e o f u h v g a b i j k l x y z w' r s p q d t : X}

/-- A row applied to a linear combination gives the same combination
    of the two row values, with any chosen output representative. -/
theorem matrix_row_combine (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rv : Aligned Q e v)
    (left : Combination Q e o i j u v x) (right : Combination Q e o k l u v z)
    (cu : Combination Q e o a b i k r) (ch : Combination Q e o a b j l s)
    (cx : Combination Q e o a b x z p) : Combination Q e o r s u v p := by
  obtain ⟨I,J,iu,jv,ij⟩ := left
  obtain ⟨K,L,ku,lv,kl⟩ := right
  obtain ⟨_,_,ai,bk,ik⟩ := cu
  obtain ⟨_,_,aj,bl,jl⟩ := ch
  obtain ⟨_,_,ax,bz,xz⟩ := cx
  have rr := an_sum_axis w (am_closed w ai (ad_axis w iu)) (am_closed w bk (ad_axis w ku)) ik
  have rs := an_sum_axis w (am_closed w aj (ad_axis w jv)) (am_closed w bl (ad_axis w lv)) jl
  obtain ⟨U,ur,_⟩ := am_total w ru r
  obtain ⟨V,vs,_⟩ := am_total w rv s
  obtain ⟨_,aI,_⟩ := am_total w (ad_axis w ax) I
  obtain ⟨_,aJ,_⟩ := am_total w (ad_axis w ax) J
  obtain ⟨_,bK,_⟩ := am_total w (ad_axis w bz) K
  obtain ⟨_,bL,_⟩ := am_total w (ad_axis w bz) L
  have first := ag_distrib w ik (packet_commute w ai (aq_comm w iu ru) aI)
    (packet_commute w bk (aq_comm w ku ru) bK) ur
  have second := ag_distrib w jl (packet_commute w aj (aq_comm w jv rv) aJ)
    (packet_commute w bl (aq_comm w lv rv) bL) vs
  exact ⟨U,V,aq_comm w ur rr,aq_comm w vs rs,
    raq_medial w (ag_distrib w ij aI aJ ax) (ag_distrib w kl bK bL bz) first second xz⟩

theorem matrix_combine (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (left : MatrixPair Q e o u h v g i j x y) (right : MatrixPair Q e o u h v g k l z w')
    (cu : Combination Q e o a b i k r) (ch : Combination Q e o a b j l s)
    (cx : Combination Q e o a b x z p) (cy : Combination Q e o a b y w' q) :
    MatrixPair Q e o u h v g r s p q :=
  ⟨matrix_row_combine w ru rv left.1 right.1 cu ch cx,
    matrix_row_combine w rh rg left.2 right.2 cu ch cy⟩

/-- A trace-zero matrix acts twice by the negative of its oriented
    area. The argument uses its two columns and no square root. -/
theorem matrix_square (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (diag : IntrinsicSum Q u g o) (area : Area Q e o u h v g d) (neg : IntrinsicSum Q d t o)
    (first : MatrixPair Q e o u h v g a b x y)
    (ta : am_mul Q e o t a p) (tb : am_mul Q e o t b q) :
    MatrixPair Q e o u h v g x y p q := by
  obtain ⟨left,right⟩ := matrix_basis w ru rh rv rg diag area neg
  obtain ⟨_,_,au,bv,_⟩ := id first.1
  have ra := ad_axis w au
  have rb := ad_axis w bv
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact matrix_combine w ru rh rv rg left right first.1 first.2
    ⟨p,o,aq_comm w ta ra,am_zero_right w rb,(zero p).2⟩
    ⟨o,q,am_zero_right w ra,aq_comm w tb rb,(zero q).1⟩

#print axioms matrix_row_combine
#print axioms matrix_combine
#print axioms matrix_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
