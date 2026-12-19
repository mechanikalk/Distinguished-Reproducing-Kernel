import HPAdjoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {Z : X}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

/-- Each null observation can be tested against the other. Conjugating
    the reverse test gives a single product for the two squared shifts.
    At distinct squares both pairings vanish for every output name. -/
theorem hp_orthogonal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F) (dd : am_mul Q e o d d z) (tt : am_mul Q e o t t Z)
    (left : HPMode Q e o K L d I F R φ ρ)
    (right : HPMode Q e o K L t I F R ψ σ) :
    ∃ A m B, F (fun j => ap_value Q e o (ρ j) (σ j)) A ∧
      F (fun j => ap_value Q e o (φ j) (ψ j)) m ∧
      am_mul Q e o z m B ∧ am_mul Q e o Z m B ∧ IntrinsicSum Q A B o ∧
      (¬ SameRow Q z Z →
        (∀ a, F (fun j => ap_value Q e o (ρ j) (σ j)) a → SameRow Q a o) ∧
        (∀ b, F (fun j => ap_value Q e o (φ j) (ψ j)) b → SameRow Q b o)) := by
  have real := (hp_skew w k' l' idx tt right).1
  obtain ⟨A,m,B,rs,xy,zm,ab⟩ :=
    hp_mixed (ρ:=ρ) (φ:=φ) (σ:=σ) (ψ:=ψ) w k' l' dd idx (left.2.2 ψ σ right.1)
  obtain ⟨C,n,E,sr,yx,Zn,ce⟩ :=
    hp_mixed (ρ:=σ) (φ:=ψ) (σ:=ρ) (ψ:=φ) w k' l' tt idx (right.2.2 φ ρ left.1)
  have ca := hp_reverse (φ:=σ) (ψ:=ρ) w idx sr rs
  have nm := hp_reverse (φ:=ψ) (ψ:=φ) w idx yx xy
  obtain ⟨u,Zu,_⟩ := am_total w (am_star_axis w real) m
  obtain ⟨v,av⟩ := (an_group w).reversible.toProbeSum.total A u
  have vo := am_star_congr w (ap_star_add w ca (ac_star_product w real nm Zn Zu) ce av)
    am_star_zero am_refl
  have eq := an_unique w ((ag_rows w am_refl am_refl vo).mp av) ab
  have Zm := am_move w Zu am_refl am_refl eq
  refine ⟨A,m,B,rs,xy,zm,Zm,ab,?_⟩
  intro diff
  have rm := am_star_axis w (am_star_rev w nm)
  have mo : SameRow Q m o := by
    rcases ro_cases w m with blank|live
    · exact blank
    exact (diff ((am_cancel w live (aq_comm w zm rm) (aq_comm w Zm rm)).mpr am_refl)).elim
  have ao := (rc_add_zero w ((am_zero w zm).mpr (.inr mo))).mp ab
  exact ⟨fun _ ha => am_trans (index_single (u':=fun j => ap_value Q e o (ρ j) (σ j))
      w idx (fun _ _ _ _ x y => ap_unique w x y) ha rs) ao,
    fun _ hb => am_trans (index_single (u':=fun j => ap_value Q e o (φ j) (ψ j))
      w idx (fun _ _ _ _ x y => ap_unique w x y) hb xy) mo⟩

#print axioms hp_orthogonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
