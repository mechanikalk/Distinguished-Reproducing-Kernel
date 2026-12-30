import HRSide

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

/-- The jump is in the boundary reading. The position is continuous. -/
def HRRun (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop)
    (z : X) (Δ : ((X → X → X) × α × α) → X) (q c x y j : X) (Φ Ρ : ((X → X → X) × α × α) → X) : Prop :=
  ∃ h r, HRSide Q e o I F A z (fun l => Δ (HKLeft ι l)) o q x h
      (fun l => Φ (HKLeft ι l)) (fun l => Ρ (HKLeft ι l)) ∧
    IntrinsicSum Q r c h ∧ HRSide Q e o I F A z (fun l => Δ (HKRight ι l)) x r y j
      (fun l => Φ (HKRight ι l)) (fun l => Ρ (HKRight ι l))

def HRFixed (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop)
    (z q c x : X) (Φ Ρ : ((X → X → X) × α × α) → X) : Prop :=
  ∃ y j, HRRun Q e o I F ι A z (fun _ => o) q c x y j Φ Ρ ∧ HQEnd Q e o q y j

/-- Unit change of squared shift, fixed initial pair and blank
    final position. The outgoing reading may change freely. -/
def HRChange (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop)
    (z : X) (Φ : ((X → X → X) × α × α) → X) (c : X) : Prop :=
  ∃ x y j Ψ Ω, HRRun Q e o I F ι A z Φ o c x y j Ψ Ω ∧ SameRow Q y o

theorem hr_run (w : rw_marked Q e o f M D P) (drive : HRDrive Q e o I F A)
    (cover : HKCover I I ι ι J) (rz : Aligned Q e z) (axis : HKAxis Q e J Δ)
    (rq : Aligned Q e q) (rc : Aligned Q e c) :
    ∃ x y j Φ Ρ, HRRun Q e o I F ι A z Δ q c x y j Φ Ρ := by
  obtain ⟨low,high⟩ := (hk_axis cover).mp axis
  obtain ⟨x,h,φ,ρ,one⟩ := drive z _ o q rz low (am_null w) rq
  obtain ⟨r,cr⟩ := (an_group w).reversible.onto c h
  have rr := az_diff_axis w rc one.2.2.2.1 cr
  obtain ⟨y,j,ψ,σ,two⟩ := drive z _ x r rz high one.2.2.1 rr
  exact ⟨x,y,j,HKPut φ ψ,HKPut ρ σ,h,r,one,an_swap w cr,two⟩

theorem hr_axis (cover : HKCover I I ι ι J)
    (run : HRRun Q e o I F ι A z Δ q c x y j Φ Ρ) : HKAxis Q e J Φ := by
  obtain ⟨_,_,one,_,two⟩ := run
  exact (hk_axis cover).mpr ⟨one.2.2.2.2.2.1,two.2.2.2.2.2.1⟩

theorem hr_mid (head : HKHead Q ι A)
    (run : HRRun Q e o I F ι A z Δ q c x y j Φ Ρ) :
    SameRow Q (Φ (HKRight ι ι)) x := by
  obtain ⟨_,_,_,_,two⟩ := run
  exact (head _ _ _ _ two.2.2.2.2.1).1

theorem hr_aligned (w : rw_marked Q e o f M D P)
    (run : HRRun Q e o I F ι A z Δ q c x y j Φ Ρ) :
    Aligned Q e c ∧ Aligned Q e x ∧ Aligned Q e y ∧ Aligned Q e j := by
  obtain ⟨_,_,one,rc,two⟩ := run
  exact ⟨az_diff_axis w two.2.1 one.2.2.2.1 rc,two.1,two.2.2.1,two.2.2.2.1⟩

#print axioms HRRun
#print axioms HRFixed
#print axioms HRChange
#print axioms hr_run
#print axioms hr_axis
#print axioms hr_mid
#print axioms hr_aligned
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
