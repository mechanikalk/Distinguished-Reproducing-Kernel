import HKFill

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

variable {Z : X × (α → X)}

/-- Test the first position against its own weighted value. -/
theorem hk_start (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (head : HKHead Q ι A) (spike : HKSpike Q e o ι F)
    (seen : HOSeen Q e o F (fun φ => ∃ ρ, A o o φ ρ) Z) :
    am_mul Q e o Z.1 (Z.2 ι) o := by
  obtain ⟨x,ax,_⟩ := am_total w seen.1 (Z.2 ι)
  obtain ⟨φ,test⟩ := spike x
  obtain ⟨b,read⟩ := ht_read_total (A:=(e,φ)) (B:=Z) w idx am_unit seen.1
  have blank := seen.2 (e,φ) am_unit (by
    rintro ψ ⟨ρ,mem⟩ t ⟨m,c,k,sum,ec,ek,km⟩
    have pair := ho_weight w (test ψ m sum) am_one_left am_one_left ec ek km
    exact ap_unique w (ap_compat w pair am_refl (head _ _ _ _ mem).1 am_refl) (weak_zero w x)) b read
  obtain ⟨m,c,k,sum,ac,ek,km⟩ := read
  have xx := ho_weight w (test Z.2 m sum) am_one_left ax ac ek km
  exact am_move w ax am_refl am_refl ((ah_anisotropic w xx).mp blank)

/-- Every visible input agrees by rows with a genuine trial.
    Give its forward image using precisely that trial's discrepancies. -/
theorem hk_supply (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (fill : HKFill Q e o I ι A) (rz : Aligned Q e Z.1)
    (first : am_mul Q e o Z.1 (Z.2 ι) o) :
    ∃ φ ρ, A o o φ ρ ∧ (∀ j, I j → am_mul Q e o Z.1 (Z.2 j) (φ j)) ∧
      HTForth Q e o F (A o o) Z (e,ρ) := by
  obtain ⟨φ,ρ,mem,all⟩ := fill Z.2 Z.1 o o rz first
  have same : ∀ j, I j → HKRow Q e o (e,φ) Z j := by
    intro j hj x y ex ay
    exact am_trans (am_congr w ex am_one_left am_refl am_refl)
      (am_congr w (all j hj) ay am_refl am_refl)
  have forth := ht_original (R:=A o o) w idx mem
  refine ⟨φ,ρ,mem,all,rz,am_unit,?_⟩
  intro B C back a b left right
  obtain ⟨c,read⟩ := ht_read_total (A:=(e,φ)) (B:=C) w idx am_unit back.2.1
  exact am_trans (forth.2.2 _ _ back a c left read) (hk_read_change w idx same read right)

theorem hk_input (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (head : HKHead Q ι A) (spike : HKSpike Q e o ι F) (fill : HKFill Q e o I ι A) :
    HOSeen Q e o F (fun φ => ∃ ρ, A o o φ ρ) Z ↔ am_mul Q e o Z.1 (Z.2 ι) o := by
  refine ⟨hk_start w idx head spike,?_⟩
  intro first
  obtain ⟨_,_,_,_,out⟩ := hk_supply w idx fill (ad_axis w first) first
  exact (ho_ends w idx out).1

#print axioms hk_start
#print axioms hk_supply
#print axioms hk_input
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
