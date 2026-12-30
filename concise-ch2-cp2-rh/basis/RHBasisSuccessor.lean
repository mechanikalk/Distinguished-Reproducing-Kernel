import RHBasisCancel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

variable {α β γ δ ρ σ τ ε θ ν μ ξ η φ ψ χ : X}

/-- The positive-degree recurrence, including the last live degree
    and every zero beyond it. The previous coefficient is always
    taken in the central band. -/
theorem basis_successor (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hl : rc_count Q e o l) (lm : IntrinsicSum Q l e m) (mn : IntrinsicSum Q m e n)
    (bal : BasisBalance Q e o n α β γ δ)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (high : BasisScaled Q e o n j x) (mid : BasisScaled Q e o m j y)
    (low : BasisScaled Q e o l j z) (prev : BasisScaled Q e o m i c)
    (ax : am_mul Q e o α x ρ) (by' : am_mul Q e o β y σ)
    (cz : am_mul Q e o γ z τ) (dc : am_mul Q e o δ c ε)
    (rt : IntrinsicSum Q ρ τ θ) : IntrinsicSum Q θ ε σ := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  have hj := rc_succ hi ij
  have rj := am_star_axis w (rc_self w hj)
  have rn := am_star_axis w (rc_self w (rc_succ (rc_succ hl lm) mn))
  obtain ⟨k,jk⟩ := add j e
  obtain ⟨d,jd⟩ := group.reversible.onto j n
  obtain ⟨s,ns⟩ := add n j
  obtain ⟨t,et⟩ := group.reversible.onto e d
  obtain ⟨h,sh⟩ := add s e
  have rd := az_diff_axis w rj rn jd
  have rs := an_sum_axis w rn rj ns
  obtain ⟨u,ju,_⟩ := am_total w rj k
  obtain ⟨a,sa,_⟩ := am_total w rs h
  obtain ⟨b,db,_⟩ := am_total w rd s
  obtain ⟨p,dp,_⟩ := am_total w rd t
  have ru := am_closed w ju (an_sum_axis w rj am_unit jk)
  have nu := aq_live w ju (roc_live w hi ij) (roc_live w hj jk)
  obtain ⟨_,ux,_⟩ := am_total w ru x
  obtain ⟨_,uy,_⟩ := am_total w ru y
  obtain ⟨_,uz,_⟩ := am_total w ru z
  obtain ⟨_,ac,_⟩ := am_total w (am_closed w sa (an_sum_axis w rs am_unit sh)) c
  obtain ⟨_,bc,_⟩ := am_total w (am_closed w db rs) c
  obtain ⟨_,pc,_⟩ := am_total w (am_closed w dp (az_diff_axis w am_unit rd et)) c
  have neg := basis_adjacent_triple w pin hl lm mn hi ij jk jd ns (an_swap w et) sh
    ju sa db dp high mid low prev ux uy uz ac bc pc
  obtain ⟨_,aa,_⟩ := am_total w (ad_axis w ax) a
  obtain ⟨b',bb,_⟩ := am_total w (ad_axis w by') b
  obtain ⟨_,cp,_⟩ := am_total w (ad_axis w cz) p
  obtain ⟨u',du,_⟩ := am_total w (ad_axis w dc) u
  obtain ⟨_,bd⟩ := add b' u'
  have ik := basis_scalar w bal jd ns jk (an_swap w et) sh ju sa db dp aa bb cp du bd
  exact basis_cancel w nu ux uy uz ac bc pc neg aa bb cp du ik bd ax by' cz dc rt

#print axioms basis_successor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
