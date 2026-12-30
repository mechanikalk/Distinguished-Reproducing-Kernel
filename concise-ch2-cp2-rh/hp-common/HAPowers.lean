import HACommon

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
variable {K L : X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A B : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {Φ Ρ : ((X → X → X) × α × α) → X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {U V Y Z : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {a₁ b₁ a₂ b₂ : X}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- Retain the actual first sign and its component on an order
    realizing the arithmetic trace. -/
theorem ha_at (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pow : rpow_at Q e o p a x) (na : ¬ SameRow Q a o)
    (pair : HYPair Q e o K L i x z h t a) :
    ∃ r D₀, HASite Q e o K L i p a x h r D₀ := by
  obtain ⟨C,W,α,I,F,ι,A,B,J,H,N,seq,copy,twin,_,_,_,_,_,_,_,_,_,mem,_,_,present,_⟩ := pair
  obtain ⟨U,V,ev⟩ := present h ((mem h).mpr (.inl rfl))
  obtain ⟨Y,r,_,_,site⟩ := ha_site w hp pn pow (associate_self w hi x) na seq copy twin ev
  exact ⟨r,_,site⟩

/-- Starting from one prime observation, every doubled count
    followed by one step supplies an order at that same value. -/
theorem ha_odd (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (ih : am_mul Q e o i h d) (rh : Aligned Q e h) (dd : am_mul Q e o d d z)
    (lead : ProbeTrace Q e o K L i d p o) (ck : rc_count Q e o k) :
    ∃ b a x r D₀, IntrinsicSum Q k k b ∧ IntrinsicSum Q b e a ∧
      rpow_at Q e o p a x ∧ ProbeTrace Q e o K L i d x o ∧ HASite Q e o K L i p a x h r D₀ := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,kk⟩ := add k k
  obtain ⟨a,be⟩ := add b e
  have cb := count_add w ck ck kk
  obtain ⟨x,_,pow,_⟩ := rpow_total w (gaussian_axis w hp.1) (rc_succ cb be)
  have na : ¬ SameRow Q a o := fun ao => am_one_live w
    (ro_proper w (roc_nonnegative w cb) (ro_unit w).1 ((ag_rows w am_refl am_refl ao).mp be)).2
  have trace := (hj_odd w k' l' hi hp pn dd lead pow).mpr ⟨k,b,ck,kk,be⟩
  obtain ⟨t,coeff⟩ := (hv_trace w hi k' l' dd).mp trace
  obtain ⟨C,seq,val⟩ := hv_order coeff
  rcases hy_copy w hi k' l' seq with ⟨_,rfl⟩|⟨W,α,I,F,ι,A,B,copy,_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,⟨rfl,_,_,rfl,_⟩,zero,_⟩ := val
    exact (ri_two_live w zero am_refl).elim
  obtain ⟨J,H,N,twin⟩ := hq_twin w copy.1
  obtain ⟨_,_,_,_,_,_,_,_,path,zero,slope⟩ := val
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,signs⟩ :=
    hw_zero w k' l' hi seq copy twin (am_closed w dd (ad_axis w dd)) path zero slope
  obtain ⟨_,_,_,_,_,_,_,_,left,_⟩ := signs h d rh ih dd
  obtain ⟨_,r,_,_,site⟩ := ha_site w hp pn pow (associate_self w hi x) na seq copy twin left.1
  exact ⟨b,a,x,r,_,kk,be,pow,trace,site⟩

#print axioms ha_at
#print axioms ha_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
