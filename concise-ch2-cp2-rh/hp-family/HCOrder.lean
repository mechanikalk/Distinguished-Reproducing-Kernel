import HCFamily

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

variable {T₁ T₂ T₃ : X → X → X → Prop}
variable {J₀ : X → X → Prop}

theorem hc_frame (w : rw_marked Q e o f M D P)
    (copy : HVCopy Q e o K L i m C W I F ι A B)
    (twin : HQTwin Q e o I F ι A J H N) (choose : HYChoose I X)
    (sum : IndexSum Q o S G) (sep : ∀ g h, S g → S h → SameRow Q g h → g = h)
    (present : ∀ h, S h → ∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
      (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V) :
    HCFrame Q e o J H (HKJoin ι ι A A o o) N S G :=
  ⟨twin.1,hy_choose_join twin.2.1 choose choose,twin.2.2.2.1,hz_ready w copy twin,
    sum,sep,present⟩

theorem hc_power (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pow : rpow_at Q e o p a x) (xm : Associate Q e o i x m)
    (seq : HVSequence Q e o i m C) (copy : HVCopy Q e o K L i m C W I F ι A B)
    (twin : HQTwin Q e o I F ι A J H N)
    (choose : HYChoose I X) (na : ¬ SameRow Q a o) (ab : IntrinsicSum Q a a b)
    (sum : IndexSum Q o S G) (sep : ∀ g h, S g → S h → SameRow Q g h → g = h)
    (present : ∀ h, S h → ∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
      (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V) :
    ∃ k, HYList Q e o S G k ∧ (∀ l, HYList Q e o S G l → SameRow Q l k) ∧
      HZMass Q e o J H (HKJoin ι ι A A o o) N S G k b ∧
      (HYSpans Q e o H (HKJoin ι ι A A o o) N S ↔ SameRow Q k b) := by
  obtain ⟨k,list,same,acct,spans⟩ :=
    hy_power w k' l' hi hp pn pow xm seq copy twin choose na ab sum sep present
  have probe := twin.2.2.2
  refine ⟨k,list,same,hz_mass w twin.1 (hy_choose_join twin.2.1 choose choose)
    (hz_ready w copy twin) probe.1 probe.2.2.1 list present acct ?_,spans⟩
  exact fun _ _ _ => hy_share w k' l' hi hp pn pow xm seq copy twin ab

/-- Construct the order for a prescribed pair, keeping the same names
    and summation rule when the other order chooses different rows' names. -/
theorem hc_two (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pow : rpow_at Q e o p a x) (na : ¬ SameRow Q a o)
    (ab : IntrinsicSum Q a a b) (rh : Aligned Q e h)
    (ih : am_mul Q e o i h d) (dd : am_mul Q e o d d z)
    (trace : ProbeTrace Q e o K L i d x o) (hg : IntrinsicSum Q h g o)
    (list : HYList Q e o S G l) (mem : ∀ j, S j ↔ j = h ∨ j = g) :
  ∃ (C : X → X → X → X → X → X → X → X → X → X → Prop)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A B : X → X → (α → X) → (α → X) → Prop)
    (J : ((X → X → X) × α × α) → Prop)
    (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))),
    HVSequence Q e o i x C ∧ HVCopy Q e o K L i x C W I F ι A B ∧
    HQTwin Q e o I F ι A J H N ∧ HCFrame Q e o J H (HKJoin ι ι A A o o) N S G ∧
    ∃ k, HYList Q e o S G k ∧ (∀ l, HYList Q e o S G l → SameRow Q l k) ∧
      HZMass Q e o J H (HKJoin ι ι A A o o) N S G k b ∧
      (HYSpans Q e o H (HKJoin ι ι A A o o) N S ↔ SameRow Q k b) := by
  obtain ⟨t,coeff⟩ := (hv_trace w hi k' l' dd).mp trace
  obtain ⟨C,seq,val⟩ := hv_order coeff
  rcases hy_copy w hi k' l' seq with ⟨_,rfl⟩|⟨W,α,I,F,ι,A,B,copy,choose⟩
  · obtain ⟨_,_,_,_,_,_,_,_,⟨rfl,_,_,rfl,_⟩,zero,_⟩ := val
    exact (ri_two_live w zero am_refl).elim
  obtain ⟨J,H,N,twin⟩ := hq_twin w copy.1
  obtain ⟨_,_,_,_,_,_,_,_,path,zero,coeff'⟩ := id val
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,signs⟩ :=
    hw_zero w k' l' hi seq copy twin (am_closed w dd (ad_axis w dd)) path zero coeff'
  obtain ⟨g',_,_,_,hg',_,_,_,left,right,_⟩ := signs h d rh ih dd
  have gg := (an_group w).cancel hg' hg am_refl
  have present : ∀ j, S j → ∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
      (HMCore Q e o H (HKJoin ι ι A A o o) N) j U V := by
    intro j sj
    rcases (mem j).mp sj with rfl|rfl
    · exact ⟨_,_,left.1⟩
    exact ⟨_,_,right.1.1,right.1.2.1,fun _ cy _ _ uy vy =>
      am_move w (right.1.2.2 _ cy _ _ uy vy) gg am_refl am_refl⟩
  exact ⟨C,W,α,I,F,ι,A,B,J,H,N,seq,copy,twin,hc_frame w copy twin choose list.1 list.2.1 present,
    hc_power w k' l' hi hp pn pow (associate_self w hi x) seq copy twin choose na ab list.1 list.2.1 present⟩

#print axioms hc_frame
#print axioms hc_power
#print axioms hc_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
