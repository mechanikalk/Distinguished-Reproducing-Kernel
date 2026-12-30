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
variable {e o f b d q T B C H G R S : X}

/-- Both square tests force the same reading. For opposite trace
    roots the nonnegative rows B − b and b + C would sum to zero,
    although the first has positive product q with b + B. -/
theorem bg_sign (w : rw_marked Q e o f M D P)
    (pq : ro_positive Q e o q) (bb : am_mul Q e o b b d)
    (qd : IntrinsicSum Q q d T) (BB : am_mul Q e o B B T) (CC : am_mul Q e o C C T)
    (bB : IntrinsicSum Q b B H) (bC : IntrinsicSum Q b C G)
    (hh : IntrinsicSum Q H H R) (gg : IntrinsicSum Q G G S)
    (pr : BPSquare Q e o R) (ps : BPSquare Q e o S) : SameRow Q R S := by
  have grp := an_group w
  rcases rr_square_split w BB CC with eq|opp
  · have hg := grp.single ((ag_rows w am_refl eq am_refl).mp bB) bC
    exact grp.single ((ag_rows w hg hg am_refl).mp hh) gg
  obtain ⟨v,bv⟩ := grp.reversible.onto b B
  have vH := bf_trace_gap w bb qd BB bB bv
  have vG := az_rotate w (an_swap w bv) bC opp
  obtain ⟨n,two⟩ := grp.reversible.toProbeSum.total e e
  have pn := ro_rise w (ro_unit w).1 (ro_unit w) two
  have rH := an_sum_axis w (ad_axis w bb) (ad_axis w BB) bB
  have rG := an_sum_axis w (ad_axis w bb) (ad_axis w CC) bC
  obtain ⟨x,rx,xx⟩ := pr
  obtain ⟨y,ry,yy⟩ := ps
  have pH := ro_quot w pn.1 ⟨x,zr_real w rx,xx⟩ pn.2 (aq_comm w ((ri_double w two).mpr hh) rH)
  have pG := ro_quot w pn.1 ⟨y,zr_real w ry,yy⟩ pn.2 (aq_comm w ((ri_double w two).mpr gg) rG)
  have nH := fun ho => pq.2 ((am_zero w vH).mpr (.inr ho))
  have pv := ro_quot w pH pq.1 nH vH
  exact (pq.2 ((am_zero w vH).mpr (.inl (ro_proper w pv pG vG).1))).elim

#print axioms bg_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
