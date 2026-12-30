import BFCandidates

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b d q T B C H : X}

/-- The two factors B − b and B + b of the square gap multiply to q. -/
theorem bf_trace_gap (w : rw_marked Q e o f M D P)
    (bb : am_mul Q e o b b d) (qd : IntrinsicSum Q q d T)
    (BB : am_mul Q e o B B T) (bB : IntrinsicSum Q b B H) (bC : IntrinsicSum Q b C B) :
    am_mul Q e o C H q := by
  obtain ⟨_,CH,_⟩ := am_total w (az_diff_axis w (ad_axis w bb) (ad_axis w BB) bC) H
  exact am_move w CH am_refl am_refl
    ((an_group w).cancel (bp_square_gap w bb BB bB bC CH) (an_swap w qd) am_refl)

/-- Choose the sign of the rational trace root so that H = b + B is
    positive. Reversing B exchanges the two factors and negates both. -/
theorem bf_trace_sign (w : rw_marked Q e o f M D P)
    (pq : ro_positive Q e o q) (rb : ZRational Q e o b) (bb : am_mul Q e o b b d)
    (qd : IntrinsicSum Q q d T) (trace : BPSquare Q e o T) :
    ∃ B H C, ZRational Q e o B ∧ am_mul Q e o B B T ∧
      IntrinsicSum Q b B H ∧ IntrinsicSum Q b C B ∧ am_mul Q e o C H q ∧
      ro_positive Q e o H := by
  obtain ⟨B,rB,BB⟩ := trace
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  obtain ⟨H,bB⟩ := add b B
  obtain ⟨C,bC⟩ := grp.reversible.onto b B
  have CH := bf_trace_gap w bb qd BB bB bC
  have rH := zr_add w rb rB bB
  rcases ro_trichotomy w (zr_real w rH) with ho|pos|⟨h,ph,Hh⟩
  · exact False.elim (pq.2 ((am_zero w CH).mpr (.inr ho)))
  · exact ⟨B,H,C,rB,BB,bB,bC,CH,pos⟩
  obtain ⟨D,BD,_⟩ := grp.inverse B
  obtain ⟨L,bD⟩ := add b D
  obtain ⟨_,bh⟩ := add b h
  have bhD := (ag_rows w am_refl am_refl
    (an_unique w (az_rotate w (an_swap w bB) bh Hh) BD)).mp bh
  have CL := az_rotate w (an_swap w bC) bD BD
  have Lh := signed_product_cancel w (ad_axis w CH) (zr_axis w rH) CH
    (show hs_sign Q o false C L from CL) (show hs_sign Q o false H h from Hh)
  have live := fun z => pq.2 ((am_zero w Lh).mpr (.inl z))
  exact ⟨D,L,h,zr_neg w rB BD,bs_neg_sq w BB BD,bD,bhD,
    aq_comm w Lh (az_diff_axis w (zr_axis w rH) (am_null w) Hh),
    ro_quot w ph.1 pq.1 ph.2 Lh,live⟩

#print axioms bf_trace_gap
#print axioms bf_trace_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
