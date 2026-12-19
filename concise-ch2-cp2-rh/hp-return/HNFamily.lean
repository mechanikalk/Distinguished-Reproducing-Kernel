import HNCopy
import HNScene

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

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

variable {γ : Type} {Λ : γ → Prop} {δ : γ → γ}
variable {U₀ V₀ Y₀ Z₀ P₀ R₀ T₀ S₀ U₁ V₁ Y₁ Z₁ P₁ R₁ T₁ S₁ U₂ V₂ Y₂ Z₂ : γ → X → Prop}
variable {L₀ L₁ : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop}
variable {𝒞 : (γ → X → Prop) → Prop}

/-- The two copies supply the same return rule for the readings
    at every position. The rule is independent of any spectral test. -/
def HNBuilt (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i q : X)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
    (A : X → X → (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) : Prop :=
  HKFamily Q e o K L W I F ι ν A ∧ HMNeedle Q e o I F ι ∧ HMKeep Q e o I A ∧
    HMProbe Q e o I F (A o o) ν N ∧
    ∃ R, HNOrder Q e o K L i q W (HNView Q e o I F (A o o) N) (HNTwice Q e o F (A o o)) R ∧
      HNLaw Q e o (HNTwice Q e o F (A o o)) R ∧
      ∀ j, I j → HNEnd Q o (HNView Q e o I F (A o o) N) R (HNInput Q e o j)

theorem hn_step (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (seed : HOSpace Q e o F R N) :
    ∀ Δ, HNView Q e o I F R N Δ → HNView Q e o I F R N (HNTwice Q e o F R Δ) :=
  fun _ view => hn_forward w idx total seed (hn_forward w idx total seed view)

theorem hn_family (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (word : HKWord Q e o K L i q W) :
    ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
      (A : X → X → (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))),
      HNBuilt Q e o K L i q W I F ι ν A N := by
  obtain ⟨α,I,F,j,A,C,_,ready,seed,needle,keep,fit,dual,ports,tracks⟩ := hn_copy w k' l' hi word
  obtain ⟨S,H,sum,cover,split⟩ := hk_index w ready.1 ready.1 ready.2.1 ready.2.1
  have both := hk_ready_join w ready ready sum cover split
  obtain ⟨N,probe⟩ := hm_probe w ready seed sum cover split
  have step := hn_step w sum (hk_total w both) probe.1
  obtain ⟨R,order,law,reach⟩ := tracks _ _ _ step
  have head := ready.2.2.1
  have rev := hn_dual_join w split dual dual
  have ends := hn_ports_join cover ports ports
  obtain ⟨V,J,scene⟩ := hn_scene w both rev ends probe.1
  obtain ⟨G,left,right⟩ := hn_chart_split w cover head ready.2.1 ports scene
  have mid := hn_mid_zero w sum probe
  have first := hn_reach_end w step law reach left (hn_start_zero w both) mid
  have blank : HNZero Q o (HNView Q e o S H (HKJoin j j A A o o) N) (fun _ x => x = o) := by
    rintro _ _ _ rfl
    exact am_refl
  have second := hn_reach_end w step law reach right mid blank
  refine ⟨_,S,H,HKLeft j j,HKRight j j,HKJoin j j A A,N,
    ⟨both,(cover _).mpr (.inr ⟨j,ready.2.1,rfl⟩),?_,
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

#print axioms HNBuilt
#print axioms hn_step
#print axioms hn_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
