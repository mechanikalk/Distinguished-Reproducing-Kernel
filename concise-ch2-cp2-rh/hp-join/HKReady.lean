import HKInput
import HKReverse
import HKSelf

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

variable {S₀ : ((X → X → X) × α × β) → Prop}
variable {H : (((X → X → X) × α × β) → X → Prop) → X → Prop}
variable {Φ Ρ : ((X → X → X) × α × β) → X}

/-- These are free-endpoint comparisons. They make no reference to
    a displacement, spectral value, trace, or proposed action. -/
def HKReady (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop) : Prop :=
  IndexSum Q o I F ∧ I ι ∧ HKHead Q ι A ∧ HKFill Q e o I ι A ∧
    HKSpike Q e o ι F ∧ HKDual Q e o ι F A

theorem hk_ready_cell (w : rw_marked Q e o f M D P) (rp : Aligned Q e p) :
    HKReady Q e o (fun j => False ∨ j = e) (HKOne Q e o) e (HKCell Q e o p) :=
  ⟨index_next index_empty (fun bad => bad.elim),.inr rfl,hk_cell_head w,hk_fill_cell w rp,
    hk_spike_cell w,hk_dual_cell w rp⟩

theorem hk_ready_join (w : rw_marked Q e o f M D P)
    (first : HKReady Q e o I F ι A) (second : HKReady Q e o J G κ B)
    (sum : IndexSum Q o S₀ H) (cover : HKCover I J ι κ S₀) (split : HKSplit Q ι κ F G H) :
    HKReady Q e o S₀ H (HKLeft κ ι) (HKJoin ι κ A B) := by
  obtain ⟨_,hi,left,fill,spike,one⟩ := first
  obtain ⟨idx,_,right,ex,_,two⟩ := second
  exact ⟨sum,(cover _).mpr (.inl ⟨ι,hi,rfl⟩),hk_head left right,hk_fill_join w cover fill ex,
    hk_spike_join w idx split spike,hk_dual_join w split one two⟩

/-- Closing the two outer ends enforces precisely one initial blank.
    Both directions of the action are now supplied on the observed space. -/
theorem hk_total (w : rw_marked Q e o f M D P) (ready : HKReady Q e o I F ι A) :
    ∀ U, HOSpace Q e o F (A o o) U → ∃ V, HOAction Q e o F (A o o) U V := by
  obtain ⟨idx,_,head,fill,spike,dual⟩ := ready
  refine (hk_total_iff w idx).mpr ⟨?_,?_⟩
  · intro Z seen
    obtain ⟨_,ρ,_,_,out⟩ := hk_supply (Z:=Z) w idx fill seen.1 (hk_start w idx head spike seen)
    exact ⟨(e,ρ),out⟩
  intro Z seen
  obtain ⟨χ,blank,back⟩ := hk_back (B:=Z) w dual seen.1
  exact ⟨(e,χ),back,(hk_input w idx head spike fill).mpr
    (am_move w am_one_left am_refl am_refl blank)⟩

def HKLaw (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) : Prop :=
  (∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) ∧
  (∀ U V Y, HOAction Q e o F R U V → HOAction Q e o F R U Y → HKSame Q e o I V Y) ∧
  (∀ U V, HOAction Q e o F R U V ↔ HOTest Q e o F R U V) ∧
  (∀ U V Y, HTAction Q e o F R U V → HTValid Q e Y → HKSame Q e o I V Y → HTAction Q e o F R U Y)

theorem hk_law (w : rw_marked Q e o f M D P) (ready : HKReady Q e o I F ι A) :
    HKLaw Q e o I F (A o o) := by
  have total := hk_total w ready
  exact ⟨total,fun _ _ _ => hk_unique w ready.1 total,fun _ _ => hk_self w ready.1 total,
    fun _ _ _ => hk_replace w ready.1⟩

#print axioms HKReady
#print axioms hk_ready_cell
#print axioms hk_ready_join
#print axioms hk_total
#print axioms HKLaw
#print axioms hk_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
