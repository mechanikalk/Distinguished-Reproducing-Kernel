import HYTwo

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
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- Use the same prime, sign and square in two actual orders. -/
def HYExample (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ p n q h d z b a x,
    IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
    IntrinsicSum Q e n q ∧ am_mul Q e o h h q ∧ am_mul Q e o i h d ∧
    am_mul Q e o d d z ∧ IntrinsicSum Q q z o ∧ ProbeTrace Q e o K L i d p o ∧
    IntrinsicSum Q q q b ∧ IntrinsicSum Q b e a ∧ ¬ SameRow Q a e ∧
    rpow_at Q e o p a x ∧ ProbeTrace Q e o K L i d x o ∧
    HYPair Q e o K L i p z h n e ∧ HYPair Q e o K L i x z h n a

theorem hy_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : HYExample Q e o K L i := by
  obtain ⟨p,n,q,h,d,z,b,a,_,x,_,_,s,_,y,ei,two,hp,pn,en,hh,ih,dd,qz,lead,
    qq,be,_,pow,zero,_,_,unit,_,sy,_,py⟩ := hx_seven w k' l' hi
  have na : ¬ SameRow Q a o := fun ao => am_one_live w ((am_zero w unit).mpr (.inl ao))
  have diff : ¬ SameRow Q a e := by
    intro ae
    have es := am_congr w unit am_one_left ae am_refl
    exact py.2 ((an_group w).cancel sy
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) s).2 es)
  have rp := gaussian_axis w hp.1
  have one : rpow_at Q e o p e p := rpow_succ (rpow_null rp am_refl am_refl)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (am_one_right w rp)
  exact ⟨p,n,q,h,d,z,b,a,x,ei,two,hp,pn,en,hh,ih,dd,qz,lead,qq,be,diff,pow,zero,
    hy_pair w k' l' hi hp pn one (am_one_live w) two (ad_axis w hh) ih dd lead,
    hy_pair w k' l' hi hp pn pow na two (ad_axis w hh) ih dd zero⟩

#print axioms HYExample
#print axioms hy_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
