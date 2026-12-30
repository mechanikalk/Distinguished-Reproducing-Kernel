import HCOrder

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

/-- The same two signed readings exhaust the first core and leave a
    nonzero orthogonal remainder in the seventh. -/
def HCExample (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ p n q h d z b a x g S G,
    IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
    IntrinsicSum Q e n q ∧ am_mul Q e o h h q ∧ am_mul Q e o i h d ∧
    am_mul Q e o d d z ∧ IntrinsicSum Q q z o ∧ ProbeTrace Q e o K L i d p o ∧
    IntrinsicSum Q q q b ∧ IntrinsicSum Q b e a ∧ ¬ SameRow Q a e ∧
    rpow_at Q e o p a x ∧ ProbeTrace Q e o K L i d x o ∧
    IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧ (∀ j, S j ↔ j = h ∨ j = g) ∧
  ∃ (C : X → X → X → X → X → X → X → X → X → X → Prop)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A B : X → X → (α → X) → (α → X) → Prop)
    (J : ((X → X → X) × α × α) → Prop)
    (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))),
    HVSequence Q e o i p C ∧ HVCopy Q e o K L i p C W I F ι A B ∧
    HQTwin Q e o I F ι A J H N ∧ HCFrame Q e o J H (HKJoin ι ι A A o o) N S G ∧
  ∃ (C' : X → X → X → X → X → X → X → X → X → X → Prop)
    (W' : X → X → X → (X → X → X → Prop) → Prop)
    (α' : Type) (I' : α' → Prop) (F' : (α' → X → Prop) → X → Prop) (ι' : α')
    (A' B' : X → X → (α' → X) → (α' → X) → Prop)
    (J' : ((X → X → X) × α' × α') → Prop)
    (H' : (((X → X → X) × α' × α') → X → Prop) → X → Prop)
    (N' : (X × (((X → X → X) × α' × α') → X)) × (X × (((X → X → X) × α' × α') → X))),
    HVSequence Q e o i x C' ∧ HVCopy Q e o K L i x C' W' I' F' ι' A' B' ∧
    HQTwin Q e o I' F' ι' A' J' H' N' ∧ HCFrame Q e o J' H' (HKJoin ι' ι' A' A' o o) N' S G ∧
    HCBridge Q e o J H (HKJoin ι ι A A o o) N J' H' (HKJoin ι' ι' A' A' o o) N' S ∧
    HCWhole Q e o H (HKJoin ι ι A A o o) N S ∧
    ¬ HCSpan Q e o H' (HKJoin ι' ι' A' A' o o) N' S N' ∧
    HCFull Q e o H (HKJoin ι ι A A o o) N H' (HKJoin ι' ι' A' A' o o) N' S ∧
    ¬ HCFull Q e o H' (HKJoin ι' ι' A' A' o o) N' H (HKJoin ι ι A A o o) N S ∧
    HZFurther Q e o H' (HKJoin ι' ι' A' A' o o) N' S a b

theorem hc_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : HCExample Q e o K L i := by
  obtain ⟨p,n,q,h,d,z,b,a,x,ei,two,hp,pn,en,hh,ih,dd,qz,lead,qq,be,diff,pow,trace,
    first,_⟩ := hy_example w k' l' hi
  have rp := gaussian_axis w hp.1
  have one : rpow_at Q e o p e p := rpow_succ (rpow_null rp am_refl am_refl)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (am_one_right w rp)
  have cb := count_add w (rc_succ (rc_succ (count_one w) two) (an_swap w en))
    (rc_succ (rc_succ (count_one w) two) (an_swap w en)) qq
  have na : ¬ SameRow Q a o := fun ao => am_one_live w
    (ro_proper w (roc_nonnegative w cb) (ro_unit w).1 ((ag_rows w am_refl am_refl ao).mp be)).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,g,S,G,k,_,_,hg,distinct,mem,list,kn,_⟩ := first
  obtain ⟨c,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  obtain ⟨C,W,α,I,F,ι,A,B,J,H,N,seq,copy,twin,frame,k₁,_,same,mass,spans⟩ :=
    hc_two w k' l' hi hp pn one (am_one_live w) two (ad_axis w hh) ih dd lead hg list mem
  obtain ⟨C',W',α',I',F',ι',A',B',J',H',N',seq',copy',twin',frame',k₂,_,same',mass',spans'⟩ :=
    hc_two w k' l' hi hp pn pow na aa (ad_axis w hh) ih dd trace hg list mem
  have firstCount := am_trans (am_rev (same k list)) kn
  have lastCount := am_trans (am_rev (same' k list)) kn
  have no : ¬ SameRow Q k₂ c := fun eq =>
    diff (ri_half_unique w aa two (am_trans (am_rev eq) lastCount))
  exact ⟨p,n,q,h,d,z,b,a,x,g,S,G,ei,two,hp,pn,en,hh,ih,dd,qz,lead,qq,be,diff,pow,trace,
    hg,distinct,mem,C,W,α,I,F,ι,A,B,J,H,N,seq,copy,twin,frame,
    C',W',α',I',F',ι',A',B',J',H',N',seq',copy',twin',frame',hc_bridge w frame frame',
    (hc_whole w frame mass spans).2.mpr firstCount,
    fun span => no ((hc_whole w frame' mass' spans').1.mp span),
    (hc_full w frame frame' mass spans).mpr firstCount,
    fun full => no ((hc_full w frame' frame mass' spans').mp full),
    hz_further w two en qq be aa lastCount mass'⟩

#print axioms HCExample
#print axioms hc_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
