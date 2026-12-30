import HNOrder
import HNReach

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

/-- One free copy. The reverse comparison keeps its two boundary
    terms. Every advancing family has a run along this same word. -/
def HNCopy (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i q : X)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A C : X → X → (α → X) → (α → X) → Prop) : Prop :=
  HKWord Q e o K L i q W ∧ HKReady Q e o I F ι A ∧ HMSeed Q e o I F ι ∧
    HMNeedle Q e o I F ι ∧ HMKeep Q e o I A ∧
    (∀ d z, am_mul Q e o d d z → HKFit Q e o K L d I F A (W d)) ∧
    HNDual Q e o ι F A C ∧ HNPorts Q e o I ι C ∧
    ∀ (γ : Type) (Λ : γ → Prop) (δ : γ → γ), (∀ j, Λ j → Λ (δ j)) →
      ∃ R, HNOrder Q e o K L i q W Λ δ R ∧ HNLaw Q e o δ R ∧ HNReach Q e o I ι Λ δ A C R

theorem hn_copy (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (word : HKWord Q e o K L i q W) :
    ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
      (A C : X → X → (α → X) → (α → X) → Prop), HNCopy Q e o K L i q W I F ι A C := by
  refine word (fun q T => ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (ι : α) (A C : X → X → (α → X) → (α → X) → Prop), HNCopy Q e o K L i q T I F ι A C) ?_ ?_
  · intro p b cov pe
    have rp := ad_axis w pe
    have np := (weak_quotient w hi (unit_one w hi).1 (am_one_live w) cov pe).1.2.1
    refine ⟨X,_,_,e,HKCell Q e o p,HNCell Q e o p,
      fun _ base _ => base p b cov pe,hk_ready_cell w rp,hm_seed_cell w,hm_needle_cell w,
      hm_keep_cell w rp,fun _ _ dd => hk_cell_fit w k' l' dd rp,hn_dual_cell w rp,hn_ports_cell w rp,?_⟩
    intro γ Λ δ step
    exact ⟨HNMove Q e o Λ δ p,hn_order_start cov pe,hn_move_law w step rp,hn_reach_cell w step rp np⟩
  rintro a T p b ⟨α,I,F,ι,A,C,old,ready,seed,needle,keep,fit,dual,ports,tracks⟩ cov pa
  have rp := ad_axis w pa
  obtain ⟨ga,na⟩ := string_mark w hi (hk_at old o)
  have np := (weak_quotient w hi ga na cov pa).1.2.1
  have base := hk_ready_cell w rp
  obtain ⟨S,H,sum,cover,split⟩ := hk_index w ready.1 base.1 ready.2.1 base.2.1
  refine ⟨_,S,H,HKLeft e ι,HKJoin ι e A (HKCell Q e o p),HKJoin ι e C (HNCell Q e o p),
    fun U first next => next a T p b (old U first next) cov pa,
    hk_ready_join w ready base sum cover split,hm_seed_join w base.1 cover split seed,
    hm_needle_join w ready.1 base.1 cover split needle (hm_needle_cell w),
    hm_keep_join w cover (hk_cell_head w) base.2.1 keep (hm_keep_cell w rp),?_,
    hn_dual_join w split dual (hn_dual_cell w rp),hn_ports_join cover ports (hn_ports_cell w rp),?_⟩
  · intro d z dd
    exact hk_append w cover split base.2.1 (hk_cell_head w) (fit d z dd)
      (hk_cell_fit w k' l' dd rp)
  intro γ Λ δ step
  obtain ⟨R,order,law,reach⟩ := tracks γ Λ δ step
  exact ⟨_,hn_order_append order cov pa,hn_then_law law (hn_move_law w step rp),
    hn_reach_join w cover (hk_cell_head w) base.2.1 ports reach (hn_reach_cell w step rp np)⟩

#print axioms HNCopy
#print axioms hn_copy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
