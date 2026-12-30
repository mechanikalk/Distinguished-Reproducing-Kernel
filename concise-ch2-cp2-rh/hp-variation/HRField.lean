import HRRun
import HRJoin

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
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {U V χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

variable {Φ Ρ Ψ Ω Δ Λ Ξ Γ : ((X → X → X) × α × α) → X}

/-- Test the whole graph with arbitrary final position. This keeps
    the last boundary term when the second trial is free to move. -/
def HRField (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (ν : α)
    (A : X → X → (α → X) → (α → X) → Prop)
    (z : X) (U : α → X) (c y j : X) (φ ρ : α → X) : Prop :=
  A o y φ ρ ∧ ∀ η ψ σ, A o η ψ σ →
    ∃ s a b, HRTest Q e o F z U φ ρ ψ σ s ∧
      ap_value Q e o c (ψ ν) a ∧ ap_value Q e o j η b ∧ IntrinsicSum Q a b s

theorem hr_field (w : rw_marked Q e o f M D P) (head : HKHead Q ι A)
    (split : HKSplit Q ι ι F F H) (run : HRRun Q e o I F ι A z Δ q c x y j Φ Ρ) :
    HRField Q e o H (HKRight ι ι) (HKJoin ι ι A A) z Δ c y j Φ Ρ := by
  obtain ⟨h,r,one,rc,two⟩ := run
  refine ⟨⟨x,one.2.2.2.2.1,two.2.2.2.2.1⟩,?_⟩
  rintro η Ψ Ω ⟨μ,low,high⟩
  obtain ⟨s,l,k,left,ql,hk,ls⟩ := one.2.2.2.2.2.2 o μ _ _ low
  obtain ⟨t,p,v,right,rp,jv,pt⟩ := two.2.2.2.2.2.2 μ η _ _ high
  have sk := (rc_add_zero w (ap_unique w ql (weak_zero w q))).mp (an_swap w ls)
  obtain ⟨a,ca,_⟩ := ap_total w c μ
  obtain ⟨d,pa⟩ := (an_group w).reversible.toProbeSum.total p a
  have ds := am_trans (ap_unique w (ap_add w rp ca rc pa) hk) (am_rev sk)
  have ps := (ag_rows w am_refl am_refl ds).mp pa
  obtain ⟨u,st⟩ := (an_group w).reversible.toProbeSum.total s t
  exact ⟨u,a,v,hr_test_split (U:=Δ) (Φ:=Φ) (Ρ:=Ρ) (Ψ:=Ψ) («Σ»:=Ω) w split left right st,
    ap_compat w ca am_refl (am_rev (head _ _ _ _ high).1) am_refl,jv,
    az_rotate w (an_swap w ps) pt st⟩

theorem hr_closed (w : rw_marked Q e o f M D P)
    (field : HRField Q e o F ν A z U c y j φ ρ)
    (trial : A o η ψ σ) (zero : SameRow Q η o) :
    ∃ s, HRTest Q e o F z U φ ρ ψ σ s ∧ ap_value Q e o c (ψ ν) s := by
  obtain ⟨s,a,b,test,ca,jb,ab⟩ := field.2 η ψ σ trial
  have bo := ap_unique w (ap_compat w jb am_refl zero am_refl) (weak_zero w j)
  exact ⟨s,test,ap_compat w ca am_refl am_refl ((rc_add_zero w bo).mp ab)⟩

#print axioms HRField
#print axioms hr_field
#print axioms hr_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
