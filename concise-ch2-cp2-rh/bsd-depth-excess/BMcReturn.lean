import BMcMark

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
variable {E₀ : X → Prop}

/-- Compare two distinct depths of the original coefficients.
    For ordered depths a negative entry at the later depth alone
    suffices for arbitrarily large multiples in the loss comparison.
    This applies in particular if that depth fades or either
    equation coefficient is zero. -/
def BMcResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BPzResult Q e o K L ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
    (BUIndependent Q e o A B j →
      ∃ C F, BVPick Q e o A B j C F ∧ BVOutside Q e o (BMcMark Q e o A B h j F H)) ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (¬ SameRow Q i j → ∀ b k, rc_count Q e o b → ¬ SameRow Q b o → rc_count Q e o k →
       BMcJoint Q e o G b k ∨ BMcJoint Q e o H b k) ∧
    (Smaller Q e o i j →
      ((∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ H d x ∧ Smaller Q e o x o) ∨
        BOFades Q e o (BUCoeff Q e o A B h) j ∨ SameRow Q A o ∨ SameRow Q B o) →
      ∀ k, rc_count Q e o k → BMcCancel Q e o G k ∨ BMcCancel Q e o H k)

theorem bmc_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BMcResult Q e o K L := by
  refine ⟨bpz_result w sol ee kc lc,?_⟩
  intro A B h hA hB mask nh j H other
  refine ⟨bmc_pick w hA hB mask nh other,?_⟩
  intro i G path
  refine ⟨fun diff _ _ => bmc_pair w hA hB mask nh path other diff,?_⟩
  intro ij witness k hk
  have hh := ((bu_mask w hA hB).2 h mask).1
  rcases witness with ⟨d,x,hd,nd,dx,neg⟩|fades|axis
  · exact bmc_cancel w hA hB mask nh path other ij hd nd dx neg hk
  · have thin := (bfs_thin w (bu_reading w hA hB mask).1 other).mp fades
    obtain ⟨p,_,d,x,hp,_,_,pow,_,dx,neg,_⟩ :=
      bmd_negative w hA hB mask nh other thin (bv_keep hh nh) hh nh
    obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
    exact bmc_cancel w hA hB mask nh path other ij hd nd dx neg hk
  have hj := (bo_layer w (bu_reading w hA hB mask).1 other).1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := plus e e
  obtain ⟨J,rj⟩ := plus r j
  have hr := rc_succ (count_one w) two
  obtain ⟨p,d,hp,_,_,_,pp,_,all⟩ := bul_axis w hA hB mask nh axis two
    (count_add w hr hj rj) ⟨j,hj,rj⟩ (bv_keep hh nh) hh nh
  obtain ⟨x,dx,neg⟩ := all j H other ⟨r,hr,an_swap w rj⟩
  exact bmc_cancel w hA hB mask nh path other ij (count_mul w hp.1 hp.1 pp)
    (aq_live w pp hp.2.1 hp.2.1) dx neg hk

/-- The locked input. Record the result only after constructing it. -/
theorem bmc_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BMcResult Q e o K L ∧ hs_member K L (BMcResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bmc_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BMcResult
#print axioms bmc_result
#print axioms bmc_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
