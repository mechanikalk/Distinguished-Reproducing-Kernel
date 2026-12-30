import BYqAll
import BYqLoss

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A fixed quadratic lower bound for the loss on the entire tail. -/
def BYqBoth (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∃ k b, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ rc_count Q e o b ∧ ¬ SameRow Q b o ∧
    ∀ n a x c, rc_count Q e o n → Within Q e o b n → BClLoss Q e o F n a x c →
      ∃ z t, am_mul Q e o n n z ∧ am_mul Q e o k c t ∧ Within Q e o z t

def BYqCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    BYqTail Q e o (BUCoeff Q e o A B h) ∧
    (∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      BYqTail Q e o (BSpRough Q e o t (BUCoeff Q e o A B h))) ∧
    ((∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ BUCoeff Q e o A B h d x ∧
      Smaller Q e o x o) ↔ BYqBoth Q e o (BUCoeff Q e o A B h)) ∧
    (SameRow Q A o ∨ SameRow Q B o → BYqBoth Q e o (BUCoeff Q e o A B h))

theorem byq_core (w : rw_marked Q e o f M D P) : BYqCore Q e o := by
  intro A B h hA hB mask nh
  have hh := ((bu_mask w hA hB).2 h mask).1
  have tails := fun t => byq_all (t := t) w hA hB hh nh
  have test := byq_loss w hA hB mask (by
    intro t ht nt
    obtain ⟨_,_,_,d,_,g,_,hd,nd,_,_,hg,ng,_,later⟩ := (tails t ht nt).2
    exact ⟨d,g,hd,nd,hg,ng,later⟩)
  refine ⟨(tails h hh nh).1,fun t ht nt => (tails t ht nt).2,test,?_⟩
  intro axis
  have blank : ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p e ∧ ¬ CountDvd Q e o p h ∧
      BUCoeff Q e o A B h p o := axis.elim
    (fun az => bcl_axis w hA hB mask nh az (count_one w) (am_one_live w))
    (fun bz => bcl_blank w hA hB mask nh bz (count_one w) (am_one_live w))
  obtain ⟨p,hp,_,keep,po⟩ := blank
  obtain ⟨q,hq,pp⟩ := cd_mul w hp.1 hp.1
  have ho : rc_count Q e o o := rc_null am_refl
  have oo := am_zero_right w (cd_axis w ho)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have op : Smaller Q e o o p := ⟨p,hp.1,hp.2.1,(zero p).1⟩
  rcases bng_square w hA hB mask (bo_begin (show SameRow Q o o from am_refl)) hp
    keep pp oo ho oo (zero o).1 op po (bo_inside w) with neg|⟨y,qy,neg⟩
  · exact test.mp ⟨p,o,hp.1,hp.2.1,po,neg⟩
  exact test.mp ⟨q,y,hq,aq_live w pp hp.2.1 hp.2.1,qy,neg⟩

theorem byq_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYqCore Q e o) ∧
      hs_member K L (BYqCore Q e o) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := byq_core w
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms BYqBoth
#print axioms BYqCore
#print axioms byq_core
#print axioms byq_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
