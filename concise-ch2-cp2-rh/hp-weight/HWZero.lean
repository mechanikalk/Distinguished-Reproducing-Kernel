import HWSigns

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
variable {U V Y Z S T : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

/-- All comparisons retain the same trial, its coefficient, and
    the first slot that both signed inputs share. -/
def HWZero (Q : X → X → Prop) (e o i : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop)
    (J : ((X → X → X) × α × α) → Prop)
    (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X)))
    (z q v t s : X) : Prop :=
  ∃ x Φ Ρ m, SameRow Q x v ∧ HVReturnPair Q e o I F ι A z q o t x Φ Ρ ∧
    HRSlope Q e o I F ι A H z x Φ m t ∧
    HWFirst Q e o J H N ((e,Φ),(o,Ρ)) s ∧ am_mul Q e o t s v ∧
    (∀ u, am_mul Q e o t u v ↔ SameRow Q u s) ∧
    HWSigns Q e o i J H (HKJoin ι ι A A o o) N Φ Ρ z s

variable {a₁ b₁ a₂ b₂ : X}

theorem hw_zero (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (seq : HVSequence Q e o i q C)
    (copy : HVCopy Q e o K L i q C W I F ι A B)
    (twin : HQTwin Q e o I F ι A J H N)
    (rz : Aligned Q e z) (path : C z z u a v b a₁ b₁ a₂ b₂)
    (zero : IntrinsicSum Q u b o) (coeff : IntrinsicSum Q a₁ b₂ t) :
    ∃ s, HWZero Q e o i I F ι A J H N z q v t s := by
  have walk := hv_diagonal seq path
  have port := copy.2.2 z rz _ _ _ _ _ _ _ _ path
  obtain ⟨x,Φ,Ρ,fixed,xv,x',y',j',Ψ,Ω,run,_,yo,jo⟩ :=
    hv_runs (ι:=ι) w hi walk port zero coeff
  have pair : HVReturnPair Q e o I F ι A z q o t x Φ Ρ :=
    ⟨fixed,x',y',j',Ψ,Ω,run,yo,jo⟩
  have ready := copy.1.2.1
  obtain ⟨m,slope⟩ := hv_slope w ready copy.2.1 twin (hv_area w hi walk).2.1 rz pair
  obtain ⟨_,nx,mass,pos,rt,nt,tx,_⟩ := id slope
  obtain ⟨_,_,base,_⟩ := id fixed
  obtain ⟨s,first,ts⟩ := hw_first (ρ:=Ρ) w twin.1 twin.2.2.2 (hr_aligned w base).2.1
    (hr_mid ready.2.2.1 base) nx mass pos rt nt tx
  have tv := am_move w ts am_refl am_refl xv
  refine ⟨s,x,Φ,Ρ,m,xv,pair,slope,first,tv,?_,
    hw_signs w k' l' hi copy.1 twin fixed slope first ts⟩
  intro u
  exact ⟨fun tu => (am_cancel w nt tu tv).mpr am_refl,
    fun us => am_move w tv am_refl (am_rev us) am_refl⟩

#print axioms HWZero
#print axioms hw_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
