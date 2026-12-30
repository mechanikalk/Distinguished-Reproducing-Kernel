import HKJoin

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

/-- Supply a path for any weighted input table with matching first
    value. The final value is still free. -/
def HKFill (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop) : Prop :=
  ∀ (φ : α → X) a x y, Aligned Q e a → am_mul Q e o a (φ ι) x →
    ∃ ψ σ, A x y ψ σ ∧ ∀ j, I j → am_mul Q e o a (φ j) (ψ j)

/-- A table that tests only the initial position, expressed by
    its action on all other tables. -/
def HKSpike (Q : X → X → Prop) (e o : X) {α : Type} (ι : α)
    (F : (α → X → Prop) → X → Prop) : Prop :=
  ∀ x, ∃ φ : α → X, ∀ (ψ : α → X) t, F (fun j => ap_value Q e o (φ j) (ψ j)) t →
    ap_value Q e o x (ψ ι) t

theorem hk_fill_cell (w : rw_marked Q e o f M D P) (rp : Aligned Q e p) :
    HKFill Q e o (fun j => False ∨ j = e) e (HKCell Q e o p) := by
  intro φ a x y _ ax
  obtain ⟨r,rr,pr,_⟩ := am_star_total w rp
  obtain ⟨u,rx,_⟩ := am_total w rr x
  obtain ⟨b,ub⟩ := (an_group w).reversible.onto u y
  refine ⟨fun _ => x,fun _ => b,⟨am_refl,r,u,pr,rx,ub⟩,?_⟩
  rintro _ (bad|rfl)
  · exact bad.elim
  exact ax

theorem hk_spike_cell (w : rw_marked Q e o f M D P) :
    HKSpike Q e o e (HKOne Q e o) := by
  intro x
  refine ⟨fun _ => x,?_⟩
  rintro ψ t ⟨a,b,ao,pair,ab⟩
  change a = o at ao
  cases ao
  exact ap_compat w pair am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w ab))

theorem hk_fill_join (w : rw_marked Q e o f M D P) (cover : HKCover I J ι κ S₀)
    (one : HKFill Q e o I ι A) (two : HKFill Q e o J κ B) :
    HKFill Q e o S₀ (HKLeft κ ι) (HKJoin ι κ A B) := by
  intro Φ a x y ra ax
  obtain ⟨μ,am',_⟩ := am_total w ra (Φ (HKRight ι κ))
  obtain ⟨φ,ρ,left,lo⟩ := one (fun j => Φ (HKLeft κ j)) a x μ ra ax
  obtain ⟨ψ,σ,right,hi⟩ := two (fun j => Φ (HKRight ι j)) a μ y ra am'
  refine ⟨HKPut φ ψ,HKPut ρ σ,⟨μ,left,right⟩,?_⟩
  intro j hj
  rcases (cover j).mp hj with ⟨i,mem,rfl⟩|⟨i,mem,rfl⟩
  · exact lo i mem
  exact hi i mem

theorem hk_spike_join (w : rw_marked Q e o f M D P) (idx : IndexSum Q o J G)
    (split : HKSplit Q ι κ F G H) (one : HKSpike Q e o ι F) :
    HKSpike Q e o (HKLeft κ ι) H := by
  intro x
  obtain ⟨φ,test⟩ := one x
  refine ⟨HKPut φ (fun _ => o),?_⟩
  intro Ψ t sum
  obtain ⟨a,b,lo,hi,ab⟩ := (split _ t).mp sum
  have bo := ht_blank (φ:=fun _ => o) (B:=(e,fun j => Ψ (HKRight ι j))) w idx
    (fun _ _ => am_refl) (ht_unit_read (φ:=fun _ => o) (ψ:=fun j => Ψ (HKRight ι j)) hi w am_one_left)
  exact ap_compat w (test (fun j => Ψ (HKLeft κ j)) a lo) am_refl am_refl ((rc_add_zero w bo).mp ab)

#print axioms HKFill
#print axioms HKSpike
#print axioms hk_fill_cell
#print axioms hk_spike_cell
#print axioms hk_fill_join
#print axioms hk_spike_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
