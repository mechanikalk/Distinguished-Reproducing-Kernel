import BLfJoint
import BLfTrim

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

/-- At the original coefficient, every layer admits the uniform cut.
    The paired observations and the test on their middle sums use
    one earlier selection. Lifting only applies given a free extension. -/
def BLfResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BSimResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ C x y z u s, BUClosed Q e o A B C → C x → BUPoint Q e o A B x y →
      IntrinsicSum Q y z o → BULive Q e o A B u → BUFree Q e o A B C u → rc_count Q e o s →
      ∃ x₁ y₁ z₁, BUPoint Q e o A B x₁ y₁ ∧ BUPoint Q e o A B x₁ z₁ ∧
        IntrinsicSum Q y₁ z₁ o ∧ BUSpan Q e o A B C u x₁ ∧ BUFree Q e o A B C x₁ ∧
        ¬ BUSpan Q e o A B C x₁ u ∧
        (∀ p, CountPrime Q e o p → Within Q e o p s →
          (∀ i, (BVCell Q e o p x y i ↔ BVCell Q e o p x₁ y₁ i) ∧
                (BVCell Q e o p x z i ↔ BVCell Q e o p x₁ z₁ i)) ∧
          ∀ F m a b,
            (CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x y)) m a b ↔
             CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x₁ y₁)) m a b) ∧
            (CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x z)) m a b ↔
             CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x₁ z₁)) m a b)) ∧
        BVOutside Q e o (fun p => ∀ a b i, BVCell Q e o p x a i → BVCell Q e o p x₁ b i → False)) ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ k, rc_count Q e o k → ¬ SameRow Q k o →
        ∃ b, rc_count Q e o b ∧ ∀ p n q a v l z X N,
          rc_count Q e o p → ¬ SameRow Q p o → rc_count Q e o n →
          CountDivision Q e o p n q a → ¬ SameRow Q q o → Within Q e o b q →
          BKAt Q e o G n p v → BWnRoot Q e o q l → rc_count Q e o z →
          IntrinsicSum Q z l q → am_mul Q e o p v X → am_mul Q e o n n N →
          ∃ m Y D W, BLfMiddle Q e o G p a l z m ∧ am_mul Q e o p m Y ∧
            Whole Q e o Y ∧ IntrinsicSum Q Y D X ∧ am_mul Q e o k D W ∧ Box Q e o W N) ∧
      ∀ C F, BVPick Q e o A B i C F → ¬ SameRow Q i o →
        (∃ a, rc_count Q e o a ∧ ∀ b l t,
          Within Q e o a b → rc_count Q e o l → rc_count Q e o t →
          ∃ s x y z, rc_count Q e o s ∧ C x ∧ ¬ BUFree Q e o A B C x ∧
            BSimRange Q e o A B h F G b l t s x y z ∧
            (rc_count Q e o b → ¬ SameRow Q b o → Within Q e o b l →
              ∀ r H, BVList Q e o A B r H → (∀ a b, H a b → ¬ C a) →
                ∀ d, rc_count Q e o d → ∃ p m i j, CountPrime Q e o p ∧ ¬ Within Q e o p d ∧
                  ¬ CountDvd Q e o p h ∧ am_mul Q e o p p m ∧
                  BVCell Q e o p x y i ∧ BQSeen Q e o (BVLeft Q e o A B p F) m i ∧
                  ¬ BVMarked Q e o p H i ∧ BVCell Q e o p x z j ∧
                  BQSeen Q e o (BVLeft Q e o A B p F) m j ∧ ¬ BVMarked Q e o p H j) ∧
            ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
              ∃ x₁ y₁ z₁, BUPoint Q e o A B x₁ y₁ ∧ BUPoint Q e o A B x₁ z₁ ∧
                IntrinsicSum Q y₁ z₁ o ∧ BUSpan Q e o A B C u x₁ ∧ BUFree Q e o A B C x₁ ∧
                ¬ BUSpan Q e o A B C x₁ u ∧
                (∀ p, CountPrime Q e o p → Within Q e o p s →
                  (∀ i, (BVCell Q e o p x y i ↔ BVCell Q e o p x₁ y₁ i) ∧
                        (BVCell Q e o p x z i ↔ BVCell Q e o p x₁ z₁ i)) ∧
                  ∀ F m a b,
                    (CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x y)) m a b ↔
                     CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x₁ y₁)) m a b) ∧
                    (CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x z)) m a b ↔
                     CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x₁ z₁)) m a b)) ∧
                BVOutside Q e o (fun p => ∀ a b i, BVCell Q e o p x a i → BVCell Q e o p x₁ b i → False)) ∧
        ∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
          (BOFades Q e o (BUCoeff Q e o A B h) j ↔
          ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
          ∃ b, rc_count Q e o b ∧ ∀ c l t s x y z, rc_count Q e o c → ¬ SameRow Q c o →
            Within Q e o b c → Within Q e o c l →
            C x →
            BSimRange Q e o A B h F G c l t s x y z →
            ∀ p a n m, CountPrime Q e o p → BVAt Q e o p z c →
              IntrinsicSum Q n e m → BVCell Q e o p x z m →
              BOrLoss Q e o A B h F G c p a n →
              ∀ r d u V W N, BWnRoot Q e o c r → rc_count Q e o d → IntrinsicSum Q d r c →
                BLfMiddle Q e o H p a r d u → am_mul Q e o p u V →
                am_mul Q e o k V W → am_mul Q e o n n N → Box Q e o W N)

theorem blf_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BLfResult Q e o K L := by
  refine ⟨bsim_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh
  refine ⟨fun _ _ _ _ _ _ => blf_lift w hA hB mask nh,?_⟩
  intro i G path
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  refine ⟨blf_cut w data (bwn_shift w hA hB mask nh path),?_⟩
  intro C F pick ni
  exact ⟨blf_joint w hA hB mask nh path pick ni,
    fun _ _ => blf_trim w hA hB mask nh path pick ni⟩

/-- The locked input. Record the result only after constructing it. -/
theorem blf_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BLfResult Q e o K L ∧ hs_member K L (BLfResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := blf_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BLfResult
#print axioms blf_result
#print axioms blf_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
