import OPRootBand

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

/-- The geometric sum gives r + r^(k+1) = 2 + (r−1)·(p+1).
    A prime dividing x divides the second summand since p+1 = x+x. -/
theorem op_orbit_sum (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (pow : rpow_at Q e o r k a) (read : DivisorRead Q e o a h p)
    (pe : IntrinsicSum Q p e n) (dbl : IntrinsicSum Q x x n)
    (hz : CountPrime Q e o z) (zx : CountDvd Q e o z x)
    (ke : IntrinsicSum Q k e g) (rg : rpow_at Q e o r g b)
    (rb : IntrinsicSum Q r b c) : CongruentCount Q e o z c d := by
  obtain ⟨j,hj,je⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have hp := (count_read_counts w read.2).2.2
  obtain ⟨u,_,jp⟩ := cd_mul w hj hp
  obtain ⟨l,_,jn⟩ := cd_mul w hj (rc_succ hp pe)
  have ue := op_geometric w hr pow read je ((rpow_step w pow ke).mp rg) jp
  have uj := ag_distrib w pe jp (am_one_right w (cd_axis w hj)) jn
  obtain ⟨y,ru⟩ := (an_group w).reversible.toProbeSum.total r u
  have le := bezout_translate w je uj (an_swap w ru)
  have ye := bezout_translate w ue ru rb
  have dl := an_swap w (az_rotate w le two ye)
  have nl : CountDvd Q e o n l := ⟨j,hj,aq_comm w jn (cd_axis w (rc_succ hp pe))⟩
  obtain ⟨v,hv,zv⟩ := cd_trans w (cd_add w zx zx dbl) nl
  exact residue_symm (residue_add_multiple w (rc_succ (count_one w) two) hz.1 hz.2.1 hv zv dl)

#print axioms op_orbit_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
