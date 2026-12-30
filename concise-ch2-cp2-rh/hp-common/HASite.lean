import HARead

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

/-- The order and its midpoint are fixed before naming the mode.
    Keep the two actual measurements and the relation that one
    observer can realize on this particular projected component. -/
def HASite (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p a x h r : X) (D₀ : X → X → Prop) : Prop :=
  ∃ n m, ∃ (C : X → X → X → X → X → X → X → X → X → X → Prop)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A B : X → X → (α → X) → (α → X) → Prop)
    (J : ((X → X → X) × α × α) → Prop)
    (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))),
    ∃ U V Y,
    PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
    rpow_at Q e o p a x ∧ Associate Q e o i x m ∧ ¬ SameRow Q a o ∧
    HVSequence Q e o i m C ∧ HVCopy Q e o K L i m C W I F ι A B ∧
    HQTwin Q e o I F ι A J H N ∧
    HMEigen Q e o H (HKJoin ι ι A A o o) (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V ∧
    HWPart Q e o H N U Y ∧ HTPair Q e o H Y N r ∧
    D₀ = HARead Q e o H (HKJoin ι ι A A o o) N h Y

theorem ha_site (w : rw_marked Q e o f M D P)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pow : rpow_at Q e o p a x) (xm : Associate Q e o i x m) (na : ¬ SameRow Q a o)
    (seq : HVSequence Q e o i m C) (copy : HVCopy Q e o K L i m C W I F ι A B)
    (twin : HQTwin Q e o I F ι A J H N)
    (ev : HMEigen Q e o H (HKJoin ι ι A A o o)
      (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V) :
    ∃ Y r, HWPart Q e o H N U Y ∧ HTPair Q e o H Y N r ∧
      HASite Q e o K L i p a x h r (HARead Q e o H (HKJoin ι ι A A o o) N h Y) := by
  obtain ⟨_,uu,live⟩ := ev.2.1
  have rn := ho_valid twin.2.2.2.1
  obtain ⟨Y,part⟩ := hw_part w twin.1 rn (ho_valid ev.1.1.1) uu live
  obtain ⟨r,yn⟩ := ht_pair_total w twin.1 part.1 rn
  exact ⟨Y,r,part,yn,n,m,C,W,α,I,F,ι,A,B,J,H,N,U,V,Y,
    hp,pn,pow,xm,na,seq,copy,twin,ev,part,yn,rfl⟩

/-- At a given value every possible choice of the old mode and its
    component has this weight, measured against the original midpoint. -/
theorem ha_weight (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (site : HASite Q e o K L i p a x h r D₀) :
    am_star Q e o r r ∧ ∃ b, IntrinsicSum Q a a b ∧ am_mul Q e o b r e := by
  obtain ⟨n,m,C,W,α,I,F,ι,A,B,J,H,N,U,V,Y,hp,pn,pow,xm,_,seq,copy,twin,ev,part,yn,_⟩ := site
  have seed := twin.2.2.2.1
  obtain ⟨_,un⟩ := ht_pair_total w twin.1 (ho_valid ev.1.1.1) (ho_valid seed)
  obtain ⟨_,yy⟩ := ht_pair_total w twin.1 part.1 part.1
  have read := (hw_read w twin.1 (ho_valid seed) (ho_valid ev.1.1.1)
    un (hm_detect w twin.1 ev un) part yy).1
  have diag := hw_rows w yy (hm_pair_single w twin.1 read yn)
  obtain ⟨b,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  obtain ⟨_,_,_,_,share,ss,bs⟩ := hy_share w k' l' hi hp pn pow xm seq copy twin aa ev
  obtain ⟨_,_,_,_,_,_,_,_,all,_⟩ := share
  have rr := ((all U V ev).2.2 r).mp ⟨Y,part,diag⟩
  exact ⟨ht_pair_star w twin.1 diag diag,b,aa,am_move w bs am_refl
    (ri_half_unique w ss rr am_refl) am_refl⟩

/-- Determine the two readings without using the prime-power mass. -/
theorem ha_pair (w : rw_marked Q e o f M D P)
    (site : HASite Q e o K L i p a u h r D₀) :
    D₀ x y ↔ Aligned Q e x ∧ SameRow Q x y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,twin,ev,part,_,rfl⟩ := site
  exact ha_read w twin.1 twin.2.2.2.1 ev part

#print axioms HASite
#print axioms ha_site
#print axioms ha_weight
#print axioms ha_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
