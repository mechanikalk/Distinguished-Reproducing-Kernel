import BExChecks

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

/-- The original row, the selected directions and all the corners
    of one selection are read together. The equivalence between
    independence and growth remains the open target. -/
def BExResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BSgResult Q e o K L ∧
  (∀ k c, rc_count Q e o k → ¬ SameRow Q k o → rc_count Q e o c →
    ∃ b s, rc_count Q e o b ∧ rc_count Q e o s ∧
      ∀ r, Within Q e o s r → BExRoom Q e o k b c r) ∧
  (∀ G, BOData Q e o G → ∀ i, BOFades Q e o G i → BExRecur Q e o G) ∧
  (∀ G, BOData Q e o G → ∀ r m v j x p q y z,
    rc_count Q e o r → rc_count Q e o m → ¬ SameRow Q m o →
    BOScan Q e o (BCnPart Q e o G m) o r v → Whole Q e o j → am_mul Q e o j v x →
    IntrinsicSum Q e e p → IntrinsicSum Q p p q → am_mul Q e o q m y →
    IntrinsicSum Q x y z → Within Q e o z o →
    ∃ B, rc_count Q e o B ∧ ∀ n u t s h, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o B n → BOTotal Q e o (BODiv Q e o G) n u →
      am_mul Q e o j u t → am_mul Q e o n n s → IntrinsicSum Q t s h → Within Q e o o h →
      ∀ l k b g c a, rc_count Q e o l → IntrinsicSum Q l e k → IntrinsicSum Q l k b →
        rpow_at Q e o k k g → rc_count Q e o c → am_mul Q e o g c a → Within Q e o a r →
        BExHit Q e o G r j c k b) ∧
  ∀ n, IntrinsicSum Q e e n → CountPrime Q e o n →
    ∀ s d t, rpow_at Q e o n s d → am_mul Q e o n d t →
      (BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
        ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BSgClaim Q e o n t A B h) ∧
      ∀ A B, Whole Q e o A → Whole Q e o B →
        ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
        (BUIndependent Q e o A B e ↔ BExChecks Q e o n t A B h) ∧
        ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
          (BUIndependent Q e o A B i ↔ BSgRealize Q e o A B n t G) ∧
          (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOThin Q e o G) ∧
          BExCube Q e o n t A B h i G ∧
          (¬ SameRow Q i o → ∀ j C x, BUChain Q e o A B j C →
            BULive Q e o A B x → BUFree Q e o A B C x → BExControl Q e o n t A B h i G C x) ∧
          ∀ V k H, BCuList Q e o A B i V → BCuList Q e o A B k H →
            ∀ r, rc_count Q e o r → BVOutside Q e o (BExJoint Q e o A B h i k V H G r)

theorem bex_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BExResult Q e o K L := by
  refine ⟨bsg_result w kc lc,fun _ _ hk nk hc => bex_room w hk nk hc,
    fun _ data _ => bex_descend w data,
    fun _ data _ _ _ _ _ _ _ _ _ => bex_force w data,?_⟩
  intro n two prime s d t pow nt
  refine ⟨bsg_bridge w two prime pow nt,?_⟩
  intro A B hA hB h mask nh
  have reach := bmo_reach w two prime hA hB mask nh pow nt
  refine ⟨bex_checks w two prime hA hB mask nh pow nt reach,?_⟩
  intro i G path
  have data := (bu_reading w hA hB mask).1
  have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun x _ _ hx nx => data.2.2 x x _ _ hx nx am_refl
  exact ⟨bsg_rank w hA hB mask nh path reach,bo_replace w data data same path am_refl,
    bex_cube w two prime hA hB mask nh path reach,
    fun ni _ _ _ => bex_control w two prime hA hB mask nh path ni pow nt reach,
    fun _ _ _ left right _ => bex_joint w hA hB mask nh path left right⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bex_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BExResult Q e o K L ∧ hs_member K L (BExResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bex_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BExResult
#print axioms bex_result
#print axioms bex_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
