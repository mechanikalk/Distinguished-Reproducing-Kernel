import HVCopy
import HVReturnPair
import HVArithmetic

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

variable {C₀ : X → X → X → X → X → X → X → X → X → X → Prop}
variable {J₀ : ((X → X → X) × α × α) → Prop}
variable {H₀ : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

variable {Φ Ρ Ψ Ω Δ Λ Ξ Γ : ((X → X → X) × α × α) → X}

theorem hv_realize (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i q C₀) (copy : HVCopy Q e o K L i q C₀ W I F ι A B)
    (rz : Aligned Q e z) (val : HVAt Q C₀ z z c t) :
    ∃ x Φ Ρ, HVReturnPair Q e o I F ι A z q c t x Φ Ρ := by
  obtain ⟨u,h,v,g,U,H,V,G,path,ug,UG⟩ := val
  exact hv_both w hi (hv_diagonal seq path) (copy.2.2 z rz _ _ _ _ _ _ _ _ path) ug UG

/-- The arithmetic realization already supplies a returned change.
    Its mass now excludes both a blank coefficient and a blank
    midpoint, even before exhibiting a square root of the shift. -/
theorem hv_slope (w : rw_marked Q e o f M D P)
    (ready : HKReady Q e o I F ι A) (drive : HRDrive Q e o I F A)
    (twin : HQTwin Q e o I F ι A J₀ H₀ N)
    (nq : ¬ SameRow Q q o) (rz : Aligned Q e z)
    (pair : HVReturnPair Q e o I F ι A z q o t x Φ Ρ) :
    ∃ m, HRSlope Q e o I F ι A H₀ z x Φ m t := by
  obtain ⟨fixed,x',y',j',Ψ,Ω,run,yo,_⟩ := pair
  have change : HRChange Q e o I F ι A z Φ t := ⟨x',y',j',Ψ,Ω,run,yo⟩
  obtain ⟨m,mass⟩ := hr_pair_total w twin.1 Φ Φ
  have pm := hr_positive w ready twin.2.1 twin.1 nq fixed mass
  have head := ready.2.2.1
  have star := hr_real w twin.1 head twin.2.2.1 rz fixed pm mass
  have tx := (hr_stop w twin.1 head twin.2.2.1 nq star fixed mass run).mp yo
  have nx : ¬ SameRow Q x o := fun xo =>
    pm.2 (ap_unique w (ap_compat w tx am_refl xo am_refl) (weak_zero w t))
  have nt : ¬ SameRow Q t o := fun to' =>
    pm.2 (ap_unique w (ap_compat w tx to' am_refl am_refl) (ap_zero w x))
  obtain ⟨_,_,base,_⟩ := id fixed
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := hr_response w head drive twin nq star fixed nx Φ (hr_axis twin.2.1 base)
  have ts := (eq t).mp change
  refine ⟨m,star,nx,mass,pm,(hr_aligned w run).1,nt,tx,change,
    fun blank => nt (am_trans ts (am_rev ((eq o).mp blank))),?_⟩
  intro c
  exact ⟨fun val => am_trans ((eq c).mp val) (am_rev ts),
    fun ct => (eq c).mpr (am_trans ct ts)⟩

/-- A zero in the arithmetic recursion always has a nonzero linear
    coefficient. This comparison does not require the spectral test. -/
theorem hv_live (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (coeff : HVCoefficient Q e o i z q o t) :
    am_star Q e o z z ∧ ¬ SameRow Q t o := by
  obtain ⟨u,h,v,g,U,H,V,G,walk,ug,UG⟩ := coeff
  obtain ⟨C,seq,path⟩ := hv_sequence walk
  rcases hv_copy w hi k' l' seq with ⟨_,rfl⟩|⟨W,α,I,F,ι,A,B,copy⟩
  · obtain ⟨rfl,_,_,rfl,_⟩ := path
    exact (ri_two_live w ug am_refl).elim
  obtain ⟨x,Φ,Ρ,pair⟩ := hv_both w hi walk (copy.2.2 z rz _ _ _ _ _ _ _ _ path) ug UG
  obtain ⟨J₀,H₀,N,twin⟩ := hq_twin w copy.1
  have nq := (hv_area w hi walk).2.1
  obtain ⟨_,star,_,_,_,_,nt,_⟩ := hv_slope w copy.1.2.1 copy.2.1 twin nq rz pair
  exact ⟨star,nt⟩

#print axioms hv_realize
#print axioms hv_slope
#print axioms hv_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
