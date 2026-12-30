import OPMixedSeparation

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

/-- With r=c+1=g*(j+1) and p=g*j, the first two terms in the
    shifted norm satisfy r+p*c=g+p*r. Both p*r and the remaining
    square are divisible by g². -/
theorem op_exact_adjust_sum (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hb : rc_count Q e o b) (gb : am_mul Q e o g b r) (gg : am_mul Q e o g g s)
    (ce : IntrinsicSum Q c e r) (hj : rc_count Q e o j) (je : IntrinsicSum Q j e b)
    (gj : am_mul Q e o g j p) (pc : am_mul Q e o p c i) (ri : IntrinsicSum Q r i v)
    (hu : rc_count Q e o u) (gu : CountDvd Q e o g u)
    (uu : am_mul Q e o u u m) (vm : IntrinsicSum Q v m n) : CongruentCount Q e o s n g := by
  have hp := count_mul w hg hj gj
  have hr := count_mul w hg hb gb
  obtain ⟨k,_,pr⟩ := cd_mul w hp hr
  have gp := ag_distrib w (an_swap w je) (am_one_right w (cd_axis w hg)) gj gb
  have pi := ag_distrib w (an_swap w ce) (am_one_right w (cd_axis w hp)) pc pr
  have gk := az_rotate w gp pi ri
  have sk := op_pair_dvd w hg hr ⟨j,hj,gj⟩ ⟨b,hb,gb⟩ gg pr
  have sm := op_pair_dvd w hg hu gu gu gg uu
  obtain ⟨t,km⟩ := (an_group w).reversible.toProbeSum.total k m
  obtain ⟨l,hl,sl⟩ := cd_add w sk sm km
  exact residue_symm (residue_add_multiple w hg (count_mul w hg hg gg)
    (aq_live w gg ng ng) hl sl (az_rotate w gk km vm))

#print axioms op_exact_adjust_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
