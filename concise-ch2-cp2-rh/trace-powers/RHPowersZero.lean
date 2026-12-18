import RHPowersPoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- At a phase with kth power T a quarter turn, the two kth
    powers b^k T and b^k T* sum to the zero row. -/
theorem powers_cancel (w : rw_marked Q e o f M D P)
    (uv : am_star Q e o u v) (bu : am_mul Q e o b u α) (bv : am_mul Q e o b v β)
    (turn : Turn Q e o T) (uk : rpow_at Q e o u k T) :
    ∃ A B, rpow_at Q e o α k A ∧ rpow_at Q e o β k B ∧ IntrinsicSum Q A B o := by
  obtain ⟨t,_,st,_⟩ := am_star_total w (turn_axis w turn)
  have vk := weight_star w uv uk st
  obtain ⟨r,rr,bk,_⟩ := rpow_total w (ad_axis w bu) (rpow_count uk)
  obtain ⟨A,ra,_⟩ := am_total w rr T
  obtain ⟨B,rb,_⟩ := am_total w rr t
  exact ⟨A,B,(rpow_product w bu bk uk).mpr ra,(rpow_product w bv bk vk).mpr rb,
    ag_distrib w (turn_star w turn st).1 ra rb (am_zero_right w rr)⟩

/-- An actual prime power endpoint, a shared shift, and a zero trace
    on the two original tables, obtained from the phase alone. -/
theorem powers_zero (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pb : ro_positive Q e o b) (bb : am_mul Q e o b b n)
    (nu : NormAt Q e o u e) (ux : IntrinsicSum Q u x b) (xm : NormAt Q e o x m)
    (mz : IntrinsicSum Q m z o) (cs : Casimir Q e o s c) (shift : IntrinsicSum Q c e z)
    (turn : Turn Q e o T) (uk : rpow_at Q e o u k T) :
    PrimeBand Q e o n s ∧ ∃ q, rpow_at Q e o p k q ∧ PathTrace Q e o S K L z q o := by
  obtain ⟨j,t,v,α,β,nz,je,uv,bu,bv,ab,prod,sum⟩ := powers_band w pb bb nu ux xm mz
  obtain ⟨A,B,ak,bk,zero⟩ := powers_cancel w uv bu bv turn uk
  have az := az_diff_axis w (norm_aligned w xm) (am_null w) mz
  exact ⟨⟨c,z,j,t,α,β,cs,shift,nz,je,ab,prod,sum⟩,
    powers_trace w hi eq k' l' hp pn az nz je sum prod ak bk zero⟩

/-- Measure a displacement also in reverse order, without a
    distinct-name assumption on the scalar axis. -/
theorem powers_reverse (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (rr : Aligned Q e r)
    (sx : IntrinsicSum Q s x r) (nx : NormAt Q e o x h) :
    RadialGram Q e o true s r h := by
  have group := an_group w
  obtain ⟨y,xy,_⟩ := group.inverse x
  obtain ⟨a,xa,ax⟩ := nx
  obtain ⟨b,ab,_⟩ := group.inverse a
  obtain ⟨c,_,yc,_⟩ := am_star_total w (az_diff_axis w rr rs (ro_back w sx xy))
  obtain ⟨_,ac⟩ := group.reversible.toProbeSum.total a c
  have zo := am_star_congr w (ap_star_add w xa yc xy ac) am_star_zero am_refl
  have yb := am_star_move w yc am_refl (group.cancel ac ab zo)
  have neg : hs_sign Q o false x y := xy
  have neg' : hs_sign Q o false a b := ab
  have by' := signed_product_cancel w (ad_axis w ax) (am_star_axis w (am_star_rev w xa)) ax neg neg'
  obtain ⟨_,ns⟩ := scalar_norm w rs
  obtain ⟨_,nr⟩ := scalar_norm w rr
  exact (residual_distance w ns nr (ro_back w sx xy) ⟨b,yb,by'⟩).mpr am_refl

#print axioms powers_cancel
#print axioms powers_zero
#print axioms powers_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
