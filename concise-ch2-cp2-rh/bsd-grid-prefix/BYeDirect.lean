import BYeJoint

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

/-- The starting inputs are the selected faces. At each equation,
    every retained prime uses the original scan of its returned square. -/
def BYeCore (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) : Prop :=
  BYeJoint Q e o f K L ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      ∃ T m, SameViews Q T ∧ (∀ a, T e a ↔ Q p a) ∧ RRReads Q e m T ∧
        BYeGrid Q e o f K L A B h p m ∧
        ∀ U n, SameViews Q U → (∀ a, U e a ↔ Q p a) → RRReads Q e n U →
          (∀ x y, T x y ↔ U x y) ∧ SameRow Q m n ∧ BYeGrid Q e o f K L A B h p n) ∧
    (∀ i C, BUChain Q e o A B i C →
      ∃ S, BZkChain Q e o (BYeSpan Q e o f K L A B h) i S ∧
        (∀ z, BYeSpan Q e o f K L A B h S z ↔ C z) ∧
        ∀ x, BZkStep Q (BYeSpan Q e o f K L A B h) S x ↔
          BULive Q e o A B x ∧ BUFree Q e o A B C x) ∧
    (∀ i, (∃ S, BZkChain Q e o (BYeSpan Q e o f K L A B h) i S) ↔ BUIndependent Q e o A B i) ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BViRead Q e o G)

theorem bye_core (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : BYeCore Q e o f K L := by
  refine ⟨bye_joint w kc lc,?_⟩
  intro A B h hA hB mask nh
  have hh := ((bu_mask w hA hB).2 h mask).1
  refine ⟨?_,?_,fun _ => bye_rank w sol ee kc lc hA hB hh nh,?_⟩
  · intro p hp ph
    obtain ⟨T,ok,first,unique⟩ := bvi_view w sol ee hp.1 hp.2.1
    obtain ⟨m,_,pp⟩ := cd_mul w hp.1 hp.1
    refine ⟨T,m,ok,first,(rr_sign_square w sol ee ok first).mpr pp,
      bye_grid w kc lc hA hB mask hp ph pp,?_⟩
    intro U n other next read
    have sq := (rr_sign_square w sol ee other next).mp read
    exact ⟨unique U other next,am_congr w pp sq am_refl am_refl,
      bye_grid w kc lc hA hB mask hp ph sq⟩
  · intro i C chain
    have obs := fun S z => bye_span (C:=S) (t:=z) (A:=A) (B:=B) w sol ee kc lc hh nh
    obtain ⟨S,steps,same⟩ := bzk_lift w hA hB obs chain
    exact ⟨S,steps,same,fun _ => bzk_step w hA hB obs (bu_closed w chain).2 same⟩
  intro i G path
  have src := (bu_reading w hA hB mask).1
  have chord := bwn_chord w (bo_layer w src path).2 (bwn_shift w hA hB mask nh path)
  exact (bwn_square w src path chord).trans (bvi_read w sol ee).symm

/-- The locked input. Record the result only after constructing it. -/
theorem bye_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYeCore Q e o f K L) ∧
      hs_member K L (BYeCore Q e o f K L) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bye_core w sol ee kc lc
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms BYeCore
#print axioms bye_core
#print axioms bye_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
