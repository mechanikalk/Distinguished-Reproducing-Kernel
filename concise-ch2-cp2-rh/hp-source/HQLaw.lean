import HQTwin
import HQUnits
import HQValue

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : X → X → X → X → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

/-- Two tests of the full reading on one open graph, followed by
    the spectral comparison on its own double. -/
def HQLaw (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i q : X)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop) : Prop :=
  (∀ d z, am_mul Q e o d d z →
    (∀ c, Aligned Q e c → ∃ y j, HQRun Q o (HQTrial Q e o K L d I F A) q c y j) ∧
    (∃ t, HQRead Q e o (HQTrial Q e o K L d I F A) q t ∧
      ∀ c, HQRead Q e o (HQTrial Q e o K L d I F A) q c ↔ SameRow Q c t) ∧
    (∀ c, HQRead Q e o (HQTrial Q e o K L d I F A) q c ↔
      HQUnits Q e o (HQTrial Q e o K L d I F A) q c) ∧
    (∃ u a v g, Columns Q e o (Gaussian Q e o i) K L z q u a v g ∧
      RepresentsForm Q e o q u a v g (W d)) ∧
    ∀ u a v g, Columns Q e o (Gaussian Q e o i) K L z q u a v g →
      RepresentsForm Q e o q u a v g (W d) →
      (∀ c, HQRead Q e o (HQTrial Q e o K L d I F A) q c ↔ Diagonal Q u v g c) ∧
      ∀ c y j, HQRun Q o (HQTrial Q e o K L d I F A) q c y j →
        (HQEnd Q e o q y j ↔ Diagonal Q u v g c)) ∧
  (∃ (J : ((X → X → X) × α × α) → Prop)
    (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))), HQTwin Q e o I F ι A J H N) ∧
  ∀ J H N, HQTwin Q e o I F ι A J H N →
    HNBuilt Q e o K L i q W J H (HKLeft ι ι) (HKRight ι ι) (HKJoin ι ι A A) N ∧
    HMLaw Q e o J H (HKJoin ι ι A A o o) N ∧
    ∀ h d, Aligned Q e h → am_mul Q e o i h d →
      (HQRead Q e o (HQTrial Q e o K L d I F A) q o ↔
        ∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
          (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V)

theorem hq_law (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (copy : HNCopy Q e o K L i q W I F ι A B) :
    HQLaw Q e o K L i q W I F ι A := by
  have fits := copy.2.2.2.2.2.1
  refine ⟨?_,hq_twin w copy,?_⟩
  · intro d z dd
    have path := hk_at copy.1 d
    have fit := fits d z dd
    obtain ⟨u,a,v,g,col,rep⟩ := columns_of_string w hi k' l' dd path
    refine ⟨fun _ => hq_run w hi k' l' dd path fit,
      hq_unique w hi k' l' dd path fit col rep,?_,⟨u,a,v,g,col,rep⟩,?_⟩
    · intro c
      exact (hq_value w hi k' l' dd path fit col rep).trans
        (hq_pair w hi k' l' dd path fit rep).symm
    intro u' a' v' g' col' rep'
    exact ⟨fun _ => hq_value w hi k' l' dd path fit col' rep',
      fun _ _ _ => hq_stop w hi k' l' path fit col' rep'⟩
  intro J H N twin
  have built := hq_built w copy twin
  refine ⟨built,hm_law w twin.1 (hk_total w built.1.1) twin.2.2.2.1,?_⟩
  intro h d rh ih
  obtain ⟨z,dd,_⟩ := am_total w (am_closed w ih rh) d
  have path := hk_at copy.1 d
  obtain ⟨u,a,v,g,col,rep⟩ := columns_of_string w hi k' l' dd path
  exact (hq_value w hi k' l' dd path (fits _ _ dd) col rep).trans
    (hn_diagonal w k' l' hi copy.1 built rh ih dd col rep).1.symm

#print axioms HQLaw
#print axioms hq_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
