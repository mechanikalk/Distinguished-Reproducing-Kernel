import RHTraceSwap
import RHTraceZero

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i z s c q b : X} {S : X → Prop} {K L : X → X → X → Prop}

/-- Agreement across all path orders singles out the zero shift. -/
theorem trace_agreement (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) : TraceAgreement Q e o S K L z ↔ z = o := by
  constructor
  · intro agree
    obtain ⟨x,t,d,left,right,force⟩ := trace_witness w pin hi eq k' l' rz
    exact force (agree x t d left right)
  intro zo
  subst z
  exact zero_agreement w pin hi eq k' l'

/-- The shifted Casimir is the square of the gap between s and its
    partner. Its vanishing identifies the midpoint of the unit. -/
theorem midpoint_agreement (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rs : Aligned Q e s) (cas : Casimir Q e o s c) (shift : IntrinsicSum Q c e z) :
    TraceAgreement Q e o S K L z ↔ IntrinsicSum Q s s e := by
  obtain ⟨t,_,_,_,st,prod,neg,twice,four⟩ := cas
  have group := an_group w
  obtain ⟨d,diff⟩ := group.reversible.onto t s
  have dd := shift_square w st prod neg twice four shift diff
  have rd := az_diff_axis w (az_diff_axis w rs am_unit st) rs diff
  refine (trace_agreement w pin hi eq k' l' (am_closed w dd rd)).trans ?_
  constructor
  · intro zo
    subst z
    have dz : SameRow Q d o := ((am_zero w dd).mp am_refl).elim id id
    exact (ag_rows w am_refl ((rc_add_zero w dz).mp diff) am_refl).mp st
  intro ss
  have ts := group.cancel st ss am_refl
  have dz := group.cancel diff (group.reversible.toProbeSum.zero (ra_origin w) t).2 (am_rev ts)
  exact pin (rw_exact pin (am_null w)) ((am_zero w dd).mpr (.inl dz))

/-- Packet roots lie on the nonreal part of the critical line, so they
    cannot give agreement of all raw path traces at their shift. -/
theorem packet_disagrees (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (root : PacketRoot Q e o S K L q b s)
    (cas : Casimir Q e o s c) (shift : IntrinsicSum Q c e z) :
    ¬ TraceAgreement Q e o S K L z := by
  intro agree
  obtain ⟨rs,nonreal,_,sa,plus⟩ := packet_line w pin hi eq k' l' root
  have ss := (midpoint_agreement w pin hi eq k' l' rs cas shift).mp agree
  exact nonreal (am_star_move w sa am_refl ((an_group w).cancel plus ss am_refl))

#print axioms trace_agreement
#print axioms midpoint_agreement
#print axioms packet_disagrees
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
