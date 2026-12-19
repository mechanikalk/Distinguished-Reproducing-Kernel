import HYPower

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

/-- Two distinct rows give a repetition-free enumeration. -/
theorem hy_two (w : rw_marked Q e o f M D P) (diff : ¬ SameRow Q h g)
    (two : IntrinsicSum Q e e n) :
    ∃ S G, HYList Q e o S G n ∧ ∀ j, S j ↔ j = h ∨ j = g := by
  have start : IndexSum Q o (fun j => False ∨ j = h)
      (SumNext Q (fun _ x => x = o) h) := index_next index_empty (fun bad => bad.elim)
  have fresh : ¬ (False ∨ g = h) := by
    rintro (bad|eq)
    · exact bad.elim
    cases eq
    exact diff am_refl
  refine ⟨_,_,⟨index_next start fresh,?_,?_⟩,?_⟩
  · rintro _ _ ((x|rfl)|rfl) ((y|rfl)|rfl) same
    all_goals first | exact rfl | exact x.elim | exact y.elim | exact (diff same).elim | exact (diff (am_rev same)).elim
  · exact ⟨e,e,⟨o,e,rfl,rfl,((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1⟩,rfl,two⟩
  intro j
  constructor
  · rintro ((bad|eq)|eq)
    · exact bad.elim
    · exact .inl eq
    exact .inr eq
  exact fun cs => cs.imp_left (fun eq => .inr eq)

/-- The two signs occur together on a single order. The count of
    the pair equals the doubled exponent precisely at the first power. -/
def HYPair (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i x z h n a : X) : Prop :=
  ∃ (C : X → X → X → X → X → X → X → X → X → X → Prop)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A B : X → X → (α → X) → (α → X) → Prop)
    (J : ((X → X → X) × α × α) → Prop)
    (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))),
    HVSequence Q e o i x C ∧ HVCopy Q e o K L i x C W I F ι A B ∧
    HQTwin Q e o I F ι A J H N ∧
    ∃ t g S G k b, HVAt Q C z z o t ∧ IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
      (∀ j, S j ↔ j = h ∨ j = g) ∧ HYList Q e o S G k ∧ SameRow Q k n ∧
      (∀ j, S j → ∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
        (HMCore Q e o H (HKJoin ι ι A A o o) N) j U V) ∧
      IntrinsicSum Q a a b ∧ HYAccount Q e o J H (HKJoin ι ι A A o o) N S G k b ∧
      (HYSpans Q e o H (HKJoin ι ι A A o o) N S ↔ SameRow Q k b) ∧
    (SameRow Q k b ↔ SameRow Q a e)

theorem hy_pair (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pow : rpow_at Q e o p a x) (na : ¬ SameRow Q a o)
    (two : IntrinsicSum Q e e n) (rh : Aligned Q e h)
    (ih : am_mul Q e o i h d) (dd : am_mul Q e o d d z)
    (trace : ProbeTrace Q e o K L i d x o) : HYPair Q e o K L i x z h n a := by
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
  obtain ⟨b,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  have present : ∀ j, S j → ∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
      (HMCore Q e o H (HKJoin ι ι A A o o) N) j U V := by
    intro j sj
    rcases (mem j).mp sj with rfl|rfl
    · exact ⟨_,_,left.1⟩
    exact ⟨_,_,right.1⟩
  obtain ⟨k,count,same,acct,spans⟩ := hy_power w k' l' hi hp pn pow (associate_self w hi x)
    seq copy twin choose na aa list.1 list.2.1 present
  have nk := same _ list
  refine ⟨C,W,α,I,F,ι,A,B,J,H,N,seq,copy,twin,t,g,S,G,k,b,val,hg,diff,mem,count,
    am_rev nk,present,aa,acct,spans,fun kb => ri_half_unique w aa two (am_rev (am_trans nk kb)),?_⟩
  intro ae
  exact am_rev (am_trans ((an_group w).single ((ag_rows w ae ae am_refl).mp aa) two) nk)

#print axioms hy_two
#print axioms HYPair
#print axioms hy_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
