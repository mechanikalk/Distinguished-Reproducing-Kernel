import HZSeventh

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

/-- The original two signs at the seventh power have the same
    square as at the prime. Keep the actual remaining column. -/
def HZExample (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ p n q h d z b a c x,
    IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
    IntrinsicSum Q e n q ∧ am_mul Q e o h h q ∧ am_mul Q e o i h d ∧
    am_mul Q e o d d z ∧ IntrinsicSum Q q z o ∧ ProbeTrace Q e o K L i d p o ∧
    IntrinsicSum Q q q b ∧ IntrinsicSum Q b e a ∧ IntrinsicSum Q a a c ∧
    rpow_at Q e o p a x ∧ ProbeTrace Q e o K L i d x o ∧
  ∃ (C : X → X → X → X → X → X → X → X → X → X → Prop)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A B : X → X → (α → X) → (α → X) → Prop)
    (J : ((X → X → X) × α × α) → Prop)
    (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))),
    HVSequence Q e o i x C ∧ HVCopy Q e o K L i x C W I F ι A B ∧
    HQTwin Q e o I F ι A J H N ∧
    ∃ t g S G k, HVAt Q C z z o t ∧ IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
      (∀ j, S j ↔ j = h ∨ j = g) ∧ HYList Q e o S G k ∧ SameRow Q k n ∧
      (∀ j, S j → ∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
        (HMCore Q e o H (HKJoin ι ι A A o o) N) j U V) ∧
      HZMass Q e o J H (HKJoin ι ι A A o o) N S G k c ∧
      HZFurther Q e o H (HKJoin ι ι A A o o) N S a b

theorem hz_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : HZExample Q e o K L i := by
  obtain ⟨p,n,q,h,d,z,b,a,c,x,_,_,_,_,_,ei,two,hp,pn,en,hh,ih,dd,qz,lead,
    qq,be,aa,pow,trace,_,_,unit,_⟩ := hx_seven w k' l' hi
  have na : ¬ SameRow Q a o := fun ao => am_one_live w ((am_zero w unit).mpr (.inl ao))
  have rh := ad_axis w hh
  obtain ⟨t,coeff⟩ := (hv_trace w hi k' l' dd).mp trace
  obtain ⟨C,seq,val⟩ := hv_order coeff
  rcases hy_copy w hi k' l' seq with ⟨_,rfl⟩|⟨W,α,I,F,ι,A,B,copy,choose⟩
  · obtain ⟨_,_,_,_,_,_,_,_,⟨rfl,_,_,rfl,_⟩,zero,_⟩ := val
    exact (ri_two_live w zero am_refl).elim
  obtain ⟨J,H,N,twin⟩ := hq_twin w copy.1
  obtain ⟨_,_,_,_,_,_,_,_,path,zero,coeff'⟩ := id val
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,signs⟩ :=
    hw_zero w k' l' hi seq copy twin (am_closed w dd (ad_axis w dd)) path zero coeff'
  obtain ⟨g,_,_,_,hg,diff,_,_,left,right,_⟩ := signs h d rh ih dd
  obtain ⟨S,G,list,mem⟩ := hy_two w diff two
  have present : ∀ j, S j → ∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
      (HMCore Q e o H (HKJoin ι ι A A o o) N) j U V := by
    intro j sj
    rcases (mem j).mp sj with rfl|rfl
    · exact ⟨_,_,left.1⟩
    exact ⟨_,_,right.1⟩
  obtain ⟨k,count,same,mass⟩ := hz_power w k' l' hi hp pn pow (associate_self w hi x)
    seq copy twin choose na aa list.1 list.2.1 present
  have kn := am_rev (same _ list)
  exact ⟨p,n,q,h,d,z,b,a,c,x,ei,two,hp,pn,en,hh,ih,dd,qz,lead,qq,be,aa,pow,trace,
    C,W,α,I,F,ι,A,B,J,H,N,seq,copy,twin,t,g,S,G,k,val,hg,diff,mem,count,kn,present,
    mass,hz_further w two en qq be aa kn mass⟩

#print axioms HZExample
#print axioms hz_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
