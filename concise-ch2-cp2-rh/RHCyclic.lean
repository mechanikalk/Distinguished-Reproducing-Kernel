import RHContinuant

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {g h : X}

/-- Write p = n + z + 1, q = m + z + 1 and r = l + z + 1. Reversal
    leaves the cyclic sum n*r + m*p + l*q unchanged. The given products
    already put n, m and l on the scalar axis. -/
theorem cyclic_flip (w : rw_marked Q e o f M D P)
    (nz : IntrinsicSum Q n z a) (ae : IntrinsicSum Q a e p)
    (mz : IntrinsicSum Q m z b) (be : IntrinsicSum Q b e q)
    (lz : IntrinsicSum Q l z c) (ce : IntrinsicSum Q c e r)
    (nr : am_mul Q e o n r d) (mp : am_mul Q e o m p s) (lq : am_mul Q e o l q t)
    (nq : am_mul Q e o n q u) (lp : am_mul Q e o l p v) (mr : am_mul Q e o m r x)
    (ds : IntrinsicSum Q d s y) (yt : IntrinsicSum Q y t k)
    (uv : IntrinsicSum Q u v j) (jx : IntrinsicSum Q j x h) :
    SameRow Q k h := by
  have rn := ad_axis w nr
  have rm := ad_axis w mp
  have rl := ad_axis w lq
  have sums := (an_group w).reversible.toProbeSum.total
  obtain ⟨delta,ze⟩ := sums z e
  have np := az_rotate w nz ze ae
  have mq := az_rotate w mz ze be
  have lr := az_rotate w lz ze ce
  obtain ⟨a',nl,_⟩ := am_total w rn l
  obtain ⟨_,mn,_⟩ := am_total w rm n
  obtain ⟨_,lm,_⟩ := am_total w rl m
  obtain ⟨_,nd,_⟩ := am_total w rn delta
  obtain ⟨b',md,_⟩ := am_total w rm delta
  obtain ⟨_,ld,_⟩ := am_total w rl delta
  have first := ag_distrib w lr nl nd nr
  have second := ag_distrib w np mn md mp
  have third := ag_distrib w mq lm ld lq
  have first' := ag_distrib w mq (aq_comm w mn rn) nd nq
  have second' := ag_distrib w np (aq_comm w nl rl) ld lp
  have third' := ag_distrib w lr (aq_comm w lm rm) md mr
  -- Exchange the pair products in the first two summands.
  obtain ⟨g,ab⟩ := sums a' b'
  have ug := raq_medial w (an_swap w first) second (an_swap w first') ab ds
  -- Exchange the multiples of the common offset in the last two.
  obtain ⟨_,gt⟩ := sums g t
  have vx := raq_medial w ab (an_swap w third) second' (an_swap w third') gt
  exact (an_group w).single (az_rotate w ug gt yt) (az_rotate w uv vx jx)

#print axioms cyclic_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
