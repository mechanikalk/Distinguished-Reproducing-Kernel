import HZMass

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

/-- First use only that this double is a constructed order.
    The action and the projection do not require an arithmetic endpoint. -/
theorem hz_ready (w : rw_marked Q e o f M D P)
    (copy : HVCopy Q e o K L i m C W I F ι A B)
    (twin : HQTwin Q e o I F ι A J H N) :
    ∀ U, HOSpace Q e o H (HKJoin ι ι A A o o) U →
      ∃ V, HOAction Q e o H (HKJoin ι ι A A o o) U V := by
  have ready := copy.1.2.1
  exact hk_total w (hk_ready_join w ready ready twin.1 twin.2.1 twin.2.2.1)

/-- At a positive prime power, identify the remainder by comparing
    the aggregate with each projection, including a possible last mode. -/
theorem hz_power (w : rw_marked Q e o f M D P)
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
      HZMass Q e o J H (HKJoin ι ι A A o o) N S G k b := by
  obtain ⟨k,list,same,acct,_⟩ :=
    hy_power w k' l' hi hp pn pow xm seq copy twin choose na ab sum sep present
  have probe := twin.2.2.2
  refine ⟨k,list,same,hz_mass w twin.1 (hy_choose_join twin.2.1 choose choose)
    (hz_ready w copy twin) probe.1 probe.2.2.1 list present acct ?_⟩
  exact fun _ _ _ ev => hy_share w k' l' hi hp pn pow xm seq copy twin ab ev

#print axioms hz_ready
#print axioms hz_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
