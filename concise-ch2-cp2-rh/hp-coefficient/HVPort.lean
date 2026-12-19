import HVMix
import HVCell
import HVJoin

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

variable {U V H G Y Z J R₀ R₁ : X}
variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

/-- Realize the two columns and the two changes for every incoming pair.
    Products by the endpoint clear exactly the factors on this traversal. -/
def HVPort (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (A : X → X → (α → X) → (α → X) → Prop) (z q u h v g U H V G : X) : Prop :=
  ∀ a b a' b', Aligned Q e a → Aligned Q e b → Aligned Q e a' → Aligned Q e b' →
    ∃ y j y' j' φ ρ ψ σ,
      HRSide Q e o I F A z (fun _ => o) a b y j φ ρ ∧ HRSide Q e o I F A z φ a' b' y' j' ψ σ ∧
      ∀ t l t' l', am_mul Q e o q y t → am_mul Q e o q j l →
        am_mul Q e o q y' t' → am_mul Q e o q j' l' →
        HVMix Q e o a b a' b' u v U V t t' ∧ HVMix Q e o a b a' b' h g H G l l'

theorem hv_initial (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (ra' : Aligned Q e a') (rb' : Aligned Q e b') :
    HVMix Q e o a b a' b' e o o o a a' ∧ HVMix Q e o a b a' b' o e o o b b' := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have blank : Combination Q e o a b o o o :=
    ⟨o,o,am_zero_right w ra,am_zero_right w rb,(zero o).1⟩
  exact ⟨⟨⟨a,o,am_one_right w ra,am_zero_right w rb,(zero a).2⟩,
    o,a',blank,⟨a',o,am_one_right w ra',am_zero_right w rb',(zero a').2⟩,(zero a').1⟩,
    ⟨o,b,am_zero_right w ra,am_one_right w rb,(zero b).1⟩,
    o,b',blank,⟨o,b',am_zero_right w ra',am_one_right w rb',(zero b').1⟩,(zero b').1⟩

theorem hv_first (w : rw_marked Q e o f M D P)
    (pn : NormAt Q e o p n) (np : ¬ SameRow Q p o) (pe : am_mul Q e o p e q)
    (rz : Aligned Q e z)
    (one : HVStep Q e o z n e o o o u h U H) (two : HVStep Q e o z n o e o o v g V G) :
    HVPort Q e o (fun i => False ∨ i = e) (HKOne Q e o) (HKCell Q e o p)
      z q u h v g U H V G := by
  intro a b a' b' ra rb ra' rb'
  obtain ⟨y,j,y',j',φ,ρ,ψ,σ,base,change,run⟩ := hv_cells w pn np rz ra rb ra' rb'
  refine ⟨y,j,y',j',φ,ρ,ψ,σ,base,change,?_⟩
  intro t l t' l' qt ql qt' ql'
  have step := run _ _ _ _ _ _ _ _ _ _ pe am_one_left am_one_left am_one_left am_one_left qt ql qt' ql'
  obtain ⟨pos,bound⟩ := hv_initial w ra rb ra' rb'
  exact hv_mix_step w ra rb ra' rb' one two step pos bound

variable {I₀ : ((X → X → X) × α × X) → Prop}
variable {F₀ : (((X → X → X) × α × X) → X → Prop) → X → Prop}

theorem hv_more (w : rw_marked Q e o f M D P)
    (cover : HKCover I (fun i => False ∨ i = e) ι e I₀)
    (split : HKSplit Q ι e F (HKOne Q e o) F₀)
    (pn : NormAt Q e o p n) (np : ¬ SameRow Q p o) (pq : am_mul Q e o p q m)
    (rq : Aligned Q e q) (rz : Aligned Q e z)
    (port : HVPort Q e o I F A z q u h v g U H V G)
    (one : HVStep Q e o z n u h U H x j x' j')
    (two : HVStep Q e o z n v g V G y k y' k'₀) :
    HVPort Q e o I₀ F₀ (HKJoin ι e A (HKCell Q e o p)) z m x j y k x' j' y' k'₀ := by
  intro a b a' b' ra rb ra' rb'
  obtain ⟨c,d,c',d',φ,ρ,ψ,σ,base,change,run⟩ := port a b a' b' ra rb ra' rb'
  obtain ⟨s,t,s',t',φ₁,ρ₁,ψ₁,σ₁,low,high,next⟩ := hv_cells w pn np rz base.2.2.1
    base.2.2.2.1 change.2.2.1 change.2.2.2.1
  refine ⟨s,t,s',t',HKPut φ φ₁,HKPut ρ ρ₁,HKPut ψ ψ₁,HKPut σ σ₁,
    hv_void w cover split base low,hv_join w cover split change high,?_⟩
  intro r l r' l' ms mt ms' mt'
  obtain ⟨_,qc,_⟩ := am_total w rq c
  obtain ⟨_,qd,_⟩ := am_total w rq d
  obtain ⟨_,qc',_⟩ := am_total w rq c'
  obtain ⟨_,qd',_⟩ := am_total w rq d'
  obtain ⟨pos,bound⟩ := run _ _ _ _ qc qd qc' qd'
  have step := next _ _ _ _ _ _ _ _ _ _ pq qc qd qc' qd' ms mt ms' mt'
  exact hv_mix_step w ra rb ra' rb' one two step pos bound

#print axioms HVPort
#print axioms hv_initial
#print axioms hv_first
#print axioms hv_more
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
