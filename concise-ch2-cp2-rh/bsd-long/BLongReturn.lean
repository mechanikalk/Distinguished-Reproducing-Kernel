import BLongCommon
import BLongJoint
import BLongPair
import BLongRank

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

/-- On each actual layer the two readings use the same coefficients.
    The last two conclusions concern the discrepancy alone. -/
def BLongResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BMagResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (BUIndependent Q e o A B i ↔ ∃ s C H, BVPick Q e o A B s C H ∧
      BVOutside Q e o (BLongAt Q e o A B H G)) ∧
    (∀ j, IntrinsicSum Q i e j →
      ((BOFades Q e o (BUCoeff Q e o A B h) i ∧ BOFades Q e o (BUCoeff Q e o A B h) j) ↔
        BCnAverage Q e o G ∧ BLongShort Q e o G)) ∧
    (BCnAverage Q e o G → BLongTail Q e o G) ∧
    (∀ a r n l q t x y u v, rc_count Q e o a → rc_count Q e o r → rc_count Q e o n →
      rc_count Q e o l → rc_count Q e o q →
      BLongError Q e o G a r n l t x → BLongError Q e o G a r n q t y →
      am_mul Q e o q x u → am_mul Q e o l y v → SameRow Q u v) ∧
    (∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧
      ∀ a r n l t E s v u, rc_count Q e o a → IntrinsicSum Q a e r → Within Q e o b r →
        am_mul Q e o r r n → am_mul Q e o n r t → rc_count Q e o l → BACovers Q e o r l →
        BLongError Q e o G a r n l t E → am_mul Q e o n n s →
        am_mul Q e o k E v → am_mul Q e o l s u → Box Q e o v u) ∧
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧
      ∀ p, CountPrime Q e o p → Within Q e o b p →
        ∃ r n t s, IntrinsicSum Q p e r ∧ am_mul Q e o r r n ∧
          am_mul Q e o n r t ∧ am_mul Q e o n n s ∧
          (∃ m l, rc_count Q e o m ∧ ¬ CountDvd Q e o p m ∧ am_mul Q e o p m l ∧
            rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BACovers Q e o r l) ∧
          ∀ m l, rc_count Q e o m → ¬ CountDvd Q e o p m → am_mul Q e o p m l →
            rc_count Q e o l → BACovers Q e o r l →
            ∃ E J x, BLongError Q e o G p r n l t E ∧
              BLongError Q e o (BODiv Q e o G) p r n l t J ∧
              IntrinsicSum Q E x J ∧ ¬ BPEven Q e o p x ∧
              ∀ v y u, am_mul Q e o k E v → am_mul Q e o k J y → am_mul Q e o l s u →
                Box Q e o v u ∧ Box Q e o y u

theorem blong_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BLongResult Q e o K L := by
  refine ⟨bmag_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh i G path
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  exact ⟨blong_rank w hA hB mask nh path, fun _ => blong_pair w hA hB mask nh path,
    blong_tail w data (bmag_small w hA hB mask nh path),
    fun _ _ _ _ _ _ _ _ _ _ => blong_common w data, blong_small w hA hB mask nh path,
    blong_joint w hA hB mask nh path⟩

/-- The locked input. Record the result only after constructing it. -/
theorem blong_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BLongResult Q e o K L ∧ hs_member K L (BLongResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := blong_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BLongResult
#print axioms blong_result
#print axioms blong_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
