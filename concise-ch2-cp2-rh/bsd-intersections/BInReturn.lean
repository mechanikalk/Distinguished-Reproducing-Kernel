import BInJoint
import BInSeed
import BInLaw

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The pole cube and the signed difference use the same layer count.
    The arithmetic identities also apply at depths with no chain. -/
def BInResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BPoResult Q e o K L ∧
  (∀ i, Turn Q e o i → BInSeed Q e o K L i) ∧
  ∀ n, IntrinsicSum Q e e n → CountPrime Q e o n →
    ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      (∀ k l, Whole Q e o k → BPEven Q e o n k → am_mul Q e o n k l → BInLayer Q e o A B n k l) ∧
      (∀ i d, rpow_at Q e o n i d → ∃ q, am_mul Q e o n d q ∧ BInReach Q e o A B n q ∧
        (∀ j C, BUChain Q e o A B j C → BInJoint Q e o n A B h q j C) ∧
        ∀ C x, BUClosed Q e o A B C → BPoFamily Q e o A B n q x → BUFree Q e o A B C x →
          ∀ j, rc_count Q e o j → BInControl Q e o n A B h q j C x) ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        BInLaw Q e o n G ∧ BInPair Q e o n G

theorem bin_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BInResult Q e o K L := by
  have base := bpo_result w kc lc
  refine ⟨base,fun i hi => bin_seed w (base.2.2.1 i hi),?_⟩
  intro n two prime A B hA hB h mask nh
  refine ⟨fun _ _ => bin_layer_rule w two prime hA hB,?_,?_⟩
  · intro i d pow
    obtain ⟨q,nd,hq,eq,reach⟩ := bin_reach w two prime hA hB mask nh pow
    exact ⟨q,nd,reach,fun _ _ => bin_joint w two prime hA hB mask nh hq eq reach,
      fun _ _ old pole free _ => bin_control w two prime hA hB mask nh hq eq reach old pole free⟩
  intro i G path
  have src := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  exact ⟨bin_law w two prime src one fac,bin_pair w two hA hB mask path⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bin_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BInResult Q e o K L ∧ hs_member K L (BInResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bin_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BInResult
#print axioms bin_result
#print axioms bin_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
