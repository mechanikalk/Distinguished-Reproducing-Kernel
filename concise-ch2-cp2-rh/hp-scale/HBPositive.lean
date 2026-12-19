import HBTransfer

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
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C D₁ E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

variable {T₁ T₂ T₃ : X → X → X → Prop}
variable {J₀ : X → X → Prop}

/-- The extra orientation test asks for a positive image of the unit.
    The comparison itself still uses every measured pairing. -/
def HBPositive (Q : X → X → Prop) (e o : X) (T₁ T₂ : X → X → X → Prop) (c : X) : Prop :=
  ro_positive Q e o c ∧ HBFit Q e T₁ T₂ (am_mul Q e o c)

theorem hb_square (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂)
    (pos : ro_positive Q e o c) :
    HBPositive Q e o T₁ T₂ c ↔ ∃ k, am_mul Q e o c c k ∧ am_mul Q e o k r s := by
  have star := ro_self w pos.1
  constructor
  · intro trial
    obtain ⟨k,⟨d,cd,cc⟩,kr⟩ := (hb_exact w one two (am_star_axis w star)).mp trial.2
    exact ⟨k,am_move w cc am_refl (am_star_congr w cd star am_refl) am_refl,kr⟩
  rintro ⟨k,cc,kr⟩
  exact ⟨pos,hb_preserve w one two ⟨c,star,cc⟩ kr⟩

/-- Recover a positive root of the measured ratio by taking a norm. -/
theorem hb_root (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂) :
    ∃ c, HBPositive Q e o T₁ T₂ c := by
  have pr := hb_positive w one
  have ps := hb_positive w two
  obtain ⟨k,kr⟩ := ap_divide w (am_star_axis w (ro_self w pr.1))
    (am_star_axis w (ro_self w ps.1)) pr.2
  obtain ⟨u,star,sq⟩ := ro_quot w pr.1 ps.1 pr.2 kr
  obtain ⟨t,rt,tt⟩ := rr_root w (ad_axis w sq)
  obtain ⟨v,_,tv,_⟩ := am_star_total w rt
  obtain ⟨c,tc,_⟩ := am_total w rt v
  have mag : NormAt Q e o t c := ⟨v,tv,tc⟩
  have cc := norm_mul w mag mag tt (show NormAt Q e o u k from ⟨u,star,sq⟩)
  have pc : ro_positive Q e o c := ⟨rr_norm w tv tc,fun co =>
    ps.2 ((am_zero w kr).mpr (.inl ((am_zero w cc).mpr (.inl co))))⟩
  exact ⟨c,(hb_square w one two pc).mpr ⟨k,cc,kr⟩⟩

theorem hb_single (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂)
    (first : HBPositive Q e o T₁ T₂ c) (other : HBPositive Q e o T₁ T₂ d) :
    SameRow Q c d := by
  obtain ⟨_,cc,kr⟩ := (hb_square w one two first.1).mp first
  obtain ⟨_,dd,lr⟩ := (hb_square w one two other.1).mp other
  have kl := ho_cancel w (hb_positive w one).2 kr lr
  exact (rr_square_split w (am_move w cc am_refl am_refl kl) dd).resolve_right
    (fun neg => first.1.2 (ro_proper w first.1.1 other.1.1 neg).1)

theorem hb_compose (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂) (three : HBView Q e o h t T₃)
    (first : HBPositive Q e o T₁ T₂ c) (next : HBPositive Q e o T₂ T₃ d)
    (cd : am_mul Q e o c d g) : HBPositive Q e o T₁ T₃ g := by
  obtain ⟨k,cc,kr⟩ := (hb_square w one two first.1).mp first
  obtain ⟨l,dd,ls⟩ := (hb_square w two three next.1).mp next
  obtain ⟨j,lk,_⟩ := am_total w (ad_axis w ls) k
  exact (hb_square w one three (ro_times w first.1 next.1 cd)).mpr
    ⟨j,rr_square_product w cc dd cd (aq_comm w lk (ad_axis w kr)),am_compose w lk kr ls⟩

theorem hb_path (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂) (three : HBView Q e o h t T₃)
    (first : HBPositive Q e o T₁ T₂ c) (next : HBPositive Q e o T₂ T₃ d)
    (direct : HBPositive Q e o T₁ T₃ g) : am_mul Q e o c d g := by
  obtain ⟨_,cd,_⟩ := am_total w (am_star_axis w (ro_self w first.1.1)) d
  exact am_move w cd am_refl am_refl
    (hb_single w one three (hb_compose w one two three first next cd) direct)

theorem hb_inverse (w : rw_marked Q e o f M D P)
    (one : HBView Q e o h r T₁) (two : HBView Q e o h s T₂)
    (first : HBPositive Q e o T₁ T₂ c) (back : HBPositive Q e o T₂ T₁ d) :
    am_mul Q e o c d e := by
  exact hb_path w one two one first back
    ((hb_square w one one (ro_unit w)).mpr ⟨e,am_one_left,am_one_left⟩)

#print axioms HBPositive
#print axioms hb_square
#print axioms hb_root
#print axioms hb_single
#print axioms hb_compose
#print axioms hb_path
#print axioms hb_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
