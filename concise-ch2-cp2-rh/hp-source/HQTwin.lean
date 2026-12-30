import HNReturn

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

variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

/-- Make two copies of this particular graph with their old sum
    and a unit observation at their common position. -/
def HQTwin (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop)
    (J : ((X → X → X) × α × α) → Prop)
    (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))) : Prop :=
  IndexSum Q o J H ∧ HKCover I I ι ι J ∧ HKSplit Q ι ι F F H ∧
    HMProbe Q e o J H (HKJoin ι ι A A o o) (HKRight ι ι) N

theorem hq_twin (w : rw_marked Q e o f M D P)
    (copy : HNCopy Q e o K L i q W I F ι A B) :
    ∃ (J : ((X → X → X) × α × α) → Prop)
      (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
      (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))), HQTwin Q e o I F ι A J H N := by
  have ready := copy.2.1
  obtain ⟨J,H,sum,cover,split⟩ := hk_index w ready.1 ready.1 ready.2.1 ready.2.1
  obtain ⟨N,probe⟩ := hm_probe w ready copy.2.2.1 sum cover split
  exact ⟨J,H,N,sum,cover,split,probe⟩

/-- The return comparison holds for every sum, covering and probe
    meeting these tests on this double, with no change of graph. -/
theorem hq_built (w : rw_marked Q e o f M D P)
    (copy : HNCopy Q e o K L i q W I F ι A B) (twin : HQTwin Q e o I F ι A J H N) :
    HNBuilt Q e o K L i q W J H (HKLeft ι ι) (HKRight ι ι) (HKJoin ι ι A A) N := by
  obtain ⟨_,ready,_,needle,keep,fit,dual,ports,tracks⟩ := copy
  obtain ⟨sum,cover,split,probe⟩ := twin
  have both := hk_ready_join w ready ready sum cover split
  have step := hn_step w sum (hk_total w both) probe.1
  obtain ⟨R,order,law,reach⟩ := tracks _ _ _ step
  have head := ready.2.2.1
  have rev := hn_dual_join w split dual dual
  have ends := hn_ports_join cover ports ports
  obtain ⟨V,P₀,scene⟩ := hn_scene w both rev ends probe.1
  obtain ⟨G,left,right⟩ := hn_chart_split w cover head ready.2.1 ports scene
  have mid := hn_mid_zero w sum probe
  have first := hn_reach_end w step law reach left (hn_start_zero w both) mid
  have blank : HNZero Q o (HNView Q e o J H (HKJoin ι ι A A o o) N) (fun _ x => x = o) := by
    rintro _ _ _ rfl
    exact am_refl
  have second := hn_reach_end w step law reach right mid blank
  refine ⟨⟨both,(cover _).mpr (.inr ⟨ι,ready.2.1,rfl⟩),?_,
      fun _ _ dd => hk_twin w ready cover split (fit _ _ dd)⟩,
    hm_needle_join w ready.1 ready.1 cover split needle needle,
    hm_keep_join w cover head ready.2.1 keep keep,probe,R,order,law,?_⟩
  · have test : ∀ x y : (X → X → X) × α × α, x = y → SameRow Q (x.1 e o) (y.1 e o) := by
      intro x y eq
      cases eq
      exact am_refl
    exact fun eq => am_one_live w (test _ _ eq)
  intro l hl
  rcases (cover l).mp hl with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · exact first t ht
  exact second t ht

#print axioms HQTwin
#print axioms hq_twin
#print axioms hq_built
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
