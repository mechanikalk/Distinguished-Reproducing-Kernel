import OPGapState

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

/-- Both squares and both doubled products change by the same
    amount. This proves the transfer in both directions. -/
theorem op_gap_transport (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (hb : rc_count Q e o b)
    (hy : rc_count Q e o y) (hk : rc_count Q e o k)
    (step : OPGapStep Q e o u v b y k) :
    OPGapState Q e o u v b ↔ OPGapState Q e o u y k := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨a,s,uu,hs,vs,change⟩ := step
  have ha := count_add w hu hu uu
  obtain ⟨x,_,bb⟩ := cd_mul w hb hb
  obtain ⟨z,_,kk⟩ := cd_mul w hk hk
  obtain ⟨i,_,uv⟩ := cd_mul w hu hv
  obtain ⟨j,_,uy⟩ := cd_mul w hu hy
  obtain ⟨l,_,av⟩ := cd_mul w ha hv
  obtain ⟨m,_,ay⟩ := cd_mul w ha hy
  obtain ⟨t,_,as'⟩ := cd_mul w ha hs
  have xt := op_gap_delta w hb ha hs hk change bb as' kk
  have lt := ag_distrib w vs av as' ay
  have ii := ad_right w law uu uv uv av
  have jj := ad_right w law uu uy uy ay
  apply (op_gap_read w bb uv ii).trans
  apply Iff.trans _ (op_gap_read w kk uy jj).symm
  constructor
  · exact fun le => bezout_translate w le (an_swap w lt) (an_swap w xt)
  intro me
  obtain ⟨c,le⟩ := plus l e
  obtain ⟨r,tc⟩ := plus t c
  have mr := bezout_translate w le (an_swap w lt) tc
  have cx := law.cancel tc (an_swap w xt) (law.single mr me)
  exact (ag_rows w am_refl am_refl cx).mp le

#print axioms op_gap_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
