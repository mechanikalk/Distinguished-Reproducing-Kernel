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
variable {e o f p : X}
variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {ι : α} {κ : β}
variable {S₀ : ((X → X → X) × α × β) → Prop}

/-- With the last endpoint included, the discrepancy table preserves
    both the scalar axis and the directions perpendicular to the unit. -/
def HMKeep (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (A : X → X → (α → X) → (α → X) → Prop) : Prop :=
  ∀ x y φ ρ, A x y φ ρ →
    (Aligned Q e y → HKAxis Q e I φ → HKAxis Q e I ρ) ∧
    (ap_value Q e o y e o → (∀ i, I i → ap_value Q e o (φ i) e o) →
      ∀ i, I i → ap_value Q e o (ρ i) e o)

/-- At one place the returned scalar multiplies the first point.
    Adding the discrepancy gives the last endpoint. -/
theorem hm_keep_cell (w : rw_marked Q e o f M D P) (_rp : Aligned Q e p) :
    HMKeep Q e o (fun j => False ∨ j = e) (HKCell Q e o p) := by
  rintro x y φ ρ ⟨row,r,u,_,rx,add⟩
  constructor
  · rintro ry axis j (bad|eq)
    · exact bad.elim
    cases eq
    have ax := hk_aligned w (axis e (.inr rfl)) row
    exact az_diff_axis w (am_closed w rx ax) ry add
  rintro ye perp j (bad|eq)
  · exact bad.elim
  cases eq
  have xe := ap_compat w (perp e (.inr rfl)) row am_refl am_refl
  have ue := ap_linear w xe rx (am_zero_right w (ad_axis w rx))
  obtain ⟨a,re,_⟩ := ap_total w (ρ e) e
  have ya := ap_add w ue re add ((an_group w).reversible.toProbeSum.zero (ra_origin w) a).1
  exact ap_compat w re am_refl am_refl (ap_unique w ya ye)

/-- The head of the second piece supplies exactly the missing endpoint
    condition on the first piece, in either direction of the plane. -/
theorem hm_keep_join (w : rw_marked Q e o f M D P) (cover : HKCover I J ι κ S₀)
    (secondHead : HKHead Q κ B) (hκ : J κ)
    (left : HMKeep Q e o I A) (right : HMKeep Q e o J B) :
    HMKeep Q e o S₀ (HKJoin ι κ A B) := by
  rintro x y Φ Ρ ⟨μ,first,second⟩
  have mid := (secondHead _ _ _ _ second).1
  obtain ⟨low,low'⟩ := left _ _ _ _ first
  obtain ⟨high,high'⟩ := right _ _ _ _ second
  constructor
  · intro ry axis
    obtain ⟨a,b⟩ := (hk_axis cover).mp axis
    exact (hk_axis cover).mpr ⟨low (hk_aligned w (b κ hκ) mid) a,high ry b⟩
  intro ye perp j hj
  have a := fun i hi => perp _ ((cover _).mpr (.inl ⟨i,hi,rfl⟩))
  have b := fun i hi => perp _ ((cover _).mpr (.inr ⟨i,hi,rfl⟩))
  have me := ap_compat w (b κ hκ) mid am_refl am_refl
  rcases (cover j).mp hj with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact low' me a i hi
  exact high' ye b i hi

#print axioms HMKeep
#print axioms hm_keep_cell
#print axioms hm_keep_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
