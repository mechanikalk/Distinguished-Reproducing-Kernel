import HKReturn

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

/-- At every tested position, a transverse table can read just that
    position. It is blank at the head unless the head is the target. -/
def HMNeedle (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (ι : α) : Prop :=
  ∀ j, I j → ∀ b, ap_value Q e o b e o → ∃ φ : α → X,
    (∀ i, I i → ap_value Q e o (φ i) e o) ∧
    (j = ι ∨ SameRow Q (φ ι) o) ∧
    ∀ (ψ : α → X) t, F (fun i => ap_value Q e o (φ i) (ψ i)) t → ap_value Q e o b (ψ j) t

theorem hm_needle_cell (w : rw_marked Q e o f M D P) :
    HMNeedle Q e o (fun j => False ∨ j = e) (HKOne Q e o) e := by
  intro j hj b perp
  rcases hj with bad|eq
  · exact bad.elim
  refine ⟨fun _ => b,fun _ _ => perp,.inl eq,?_⟩
  cases eq
  rintro ψ t ⟨a,c,ao,pair,ac⟩
  change a = o at ao
  cases ao
  exact ap_compat w pair am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w ac))

/-- Extend a test on either side by the blank table on the other side. -/
theorem hm_needle_join (w : rw_marked Q e o f M D P)
    (idx₁ : IndexSum Q o I F) (idx₂ : IndexSum Q o J G)
    (cover : HKCover I J ι κ S₀) (split : HKSplit Q ι κ F G H)
    (left : HMNeedle Q e o I F ι) (right : HMNeedle Q e o J G κ) :
    HMNeedle Q e o S₀ H (HKLeft κ ι) := by
  intro j hj b perp
  rcases (cover j).mp hj with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · obtain ⟨φ,all,head,test⟩ := left i hi b perp
    refine ⟨HKPut φ (fun _ : β => o),?_,?_,?_⟩
    · intro k hk
      rcases (cover k).mp hk with ⟨l,hl,rfl⟩|⟨l,_,rfl⟩
      · exact all l hl
      exact ap_zero w e
    · rcases head with eq|blank
      · cases eq
        exact .inl rfl
      exact .inr blank
    intro Ψ t sum
    obtain ⟨a,c,lo,hi',ac⟩ := (split _ t).mp sum
    have co := ht_blank (φ:=fun _ => o) (B:=(e,fun l => Ψ (HKRight ι l))) w idx₂
      (fun _ _ => am_refl) (ht_unit_read (φ:=fun _ => o) (ψ:=fun l => Ψ (HKRight ι l)) hi' w am_one_left)
    exact ap_compat w (test (fun l => Ψ (HKLeft κ l)) a lo) am_refl am_refl ((rc_add_zero w co).mp ac)
  obtain ⟨φ,all,_,test⟩ := right i hi b perp
  refine ⟨HKPut (fun _ : α => o) φ,?_,.inr am_refl,?_⟩
  · intro k hk
    rcases (cover k).mp hk with ⟨l,_,rfl⟩|⟨l,hl,rfl⟩
    · exact ap_zero w e
    exact all l hl
  intro Ψ t sum
  obtain ⟨a,c,lo,hi',ac⟩ := (split _ t).mp sum
  have ao := ht_blank (φ:=fun _ => o) (B:=(e,fun l => Ψ (HKLeft κ l))) w idx₁
    (fun _ _ => am_refl) (ht_unit_read (φ:=fun _ => o) (ψ:=fun l => Ψ (HKLeft κ l)) lo w am_one_left)
  exact ap_compat w (test (fun l => Ψ (HKRight ι l)) c hi') am_refl am_refl
    ((rc_add_zero w ao).mp (an_swap w ac))

#print axioms HMNeedle
#print axioms hm_needle_cell
#print axioms hm_needle_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
